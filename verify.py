#!/usr/bin/env python3
"""verify.py -- one-command check of the DisjointGolomb package (Windows, macOS, Linux).

  python verify.py               all checks; success ends with BAD=0 and EXIT=0
  python verify.py --force-fail  plant faults one at a time; EXIT=1 if every fault is caught,
                                 EXIT=3 if one is missed, EXIT=2 if the honest controls fail
  python verify.py --search      also repeat all cells of data/weights.txt (several hours)

  Add --records-only to either of the first two commands for a package audit without a
  Lean rebuild or any search. Checks files, sources, documents, integer rows A-E and H.
  The default commands retain the full verification workflow.

Steps of the normal run (all output is ASCII):
   1. files       required files and their number, toolchain pin, lakefile (no dependencies, options),
                  .gitattributes, CITATION.cff
   2. hashes      every file against SHA256SUMS.txt (.git/, .lake/ and lake-manifest.json ignored)
   3. clean       text hygiene of every file: UTF-8 without byte order mark, one line-ending style,
                  no control or invisible format characters, non-ASCII characters only from the
                  Unicode blocks of mathematical text (SUMMARY_KO.md: also Hangul), ASCII-only file
                  names, configuration files, data and programs; MANUSCRIPT.pdf: a complete PDF file
                  without scripts, links or embedded files
   4. static      Lean sources: no sorry/axiom/native_decide/unsafe/..., imports only inside the
                  package, set_option only from a fixed list; C programs without floating point
   5. python      standard library only, FloatOps=0
   6. checker     check/integer_check.py: BAD=0, EXIT=0, the pinned number of checks
   7. docs        README.md, MANUSCRIPT.md, MANUSCRIPT.tex, SUMMARY_KO.md, CITATION.cff carry the
                  pinned numbers; the theorem order is the same in README.md, STATEMENTS.txt and PUBLIC
   8. tex         MANUSCRIPT.tex: environments, braces, citations, the sections of MANUSCRIPT.md
   8b. search     search/run_search.py: both C programs replay selected cells of data/weights.txt, J <= 12 (C compiler
                  needed; otherwise an explicit WARNING)
                  (9,13,131) is checked from search_matrix.c and dgr5.cpp records only.
   9. build       serial `lake build +Module:olean`, one module at a time in import order;
                  the lakefile sets -j1, autoImplicit=false and warningAsError=true
  10. axioms      `#print axioms` of every public theorem: no axioms
  11. all axioms  tools/AllAxioms.lean: `#print axioms` of every declaration of the package
  12. scan        tools/AxiomScan.lean: every declaration traced directly; 0 axioms
  13. statements  tools/Statements.lean output equals STATEMENTS.txt
  14. export      leanexport of the whole package (if installed)
  15. leanchecker leanchecker --from-export (if installed; otherwise an explicit WARNING)
  16. nanoda      nanoda_bin with permitted_axioms [] (if installed; otherwise an explicit WARNING)

Tools are looked up in the active toolchain's bin folder (`lean --print-prefix`) and on PATH;
the environment variables LEANEXPORT, LEANCHECKER, NANODA may point to them explicitly.
"""
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

ROOT = os.path.dirname(os.path.abspath(__file__))
PKG = 'DisjointGolomb'
TOOLCHAIN = 'leanprover/lean4:v4.37.1'
LEAN_VERSION = '4.37.1'
DATE = '2026-12-28'

PUBLIC = ['family_8_11_93', 'H_8_11_eq_93', 'H_8_11_le_93', 'column_1', 'column_2', 'column_3', 'column_4',
          'column_5', 'column_6', 'column_7', 'column_8', 'H_9_tail', 'H_10_tail', 'H_11_tail', 'H_12_tail',
          'H_13_tail', 'column_9_of_excluded', 'column_10_of_excluded', 'column_11_of_excluded',
          'column_12_of_excluded', 'H_1_13_of_excluded', 'H_2_13_of_excluded', 'H_3_13_of_excluded',
          'H_4_13_of_excluded', 'H_5_13_of_excluded', 'H_6_13_of_excluded', 'H_7_13_of_excluded',
          'H_8_13_of_excluded', 'has_9_13_135', 'has_10_13_138', 'has_11_13_148', 'H_1_14_of_excluded', 'H_2_14_of_excluded',
          'H_3_14_of_excluded', 'H_4_14_of_excluded', 'H_5_14_of_excluded', 'H_6_14_of_excluded',
          'H_7_14_of_excluded', 'H_8_14_of_excluded', 'H_9_14_of_excluded', 'H_1_15_of_excluded',
          'H_2_15_of_excluded', 'H_3_15_of_excluded', 'H_4_15_of_excluded', 'H_5_15_of_excluded',
          'H_6_15_of_excluded', 'H_7_15_of_excluded']
PUBLIC_NAMES = [PKG + '.' + n for n in PUBLIC]

# measured values (the documents state the same numbers)
SCAN_PINS = {'modules': 52, 'decls': 1791, 'theorems': 825, 'aux': 66, 'reach': 2637, 'axioms': 0, 'tops': 179, 'bad': 0}
STMT_PINS = {'definitions': 11, 'def': 10, 'inductive': 1, 'theorems': 47, 'modules': 1, 'other': 0}
NANODA_DECLS = 2719
RECORDS_ONLY = False
CHECKER_CHECKS = 85118
RECORD_CHECKS = 84980
LISTED_FILES = 81      # files listed in SHA256SUMS.txt (every file except SHA256SUMS.txt itself)

REQUIRED = ['README.md', 'MANUSCRIPT.md', 'MANUSCRIPT.tex', 'MANUSCRIPT.pdf', 'SUMMARY_KO.md',
            'CITATION.cff', 'LICENSE', 'lean-toolchain', 'lakefile.toml', '.gitattributes', 'verify.py',
            'SHA256SUMS.txt', 'STATEMENTS.txt', 'check/integer_check.py',
            'src/DisjointGolomb/Definitions.lean', 'tools/AxiomScan.lean', 'tools/AllAxioms.lean',
            'tools/Statements.lean', 'data/exclusions.txt', 'data/families.json', 'data/values.json',
            'data/weights.txt', 'search/common.h', 'search/run_search.py', 'search/search_lists.c',
            'search/search_matrix.c', 'search/dgr5.cpp', 'records/README_KO.md',
            'records/M913_N131.log', 'records/pk131.log', 'records/w131.txt']
LAKEFILE = '''name = "disjoint-golomb-h8-11-exact-lean4"
version = "1.0.0"
defaultTargets = ["DisjointGolomb"]
srcDir = "src"
moreLeanArgs = ["-j1"]
leanOptions = {autoImplicit = false, warningAsError = true}

[[lean_lib]]
name = "DisjointGolomb"
roots = ["DisjointGolomb"]
globs = ["DisjointGolomb", "DisjointGolomb.+"]
'''
CITATION_LINES = ['version: "1.1.0"', 'date-released: 2026-12-28', 'license: MIT', '  - family-names: Kim',
                  '    given-names: Kangsu', '    affiliation: "K\u039bRMA Research"',
                  '    orcid: "https://orcid.org/0009-0003-3133-8151"', '    email: KARMA082@proton.me']
# strings that each document must contain
DOC_PINS = {
    'README.md': ['85,118', '1,791', '11', '52', '2,719', '47', '25674826', 'Kangsu Kim', 'KARMA082@proton.me', '0009-0003-3133-8151', 'Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.', 'H(8,11)', '25508474', '113'],
    'MANUSCRIPT.md': ['85,118', '1,791', '11', '52', '2,719', '47', '25674826', '825', 'Kangsu Kim', 'KARMA082@proton.me', '0009-0003-3133-8151', 'Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.', 'H(8,11)', '25508474', '113'],
    'MANUSCRIPT.tex': ['85,118', '1,791', '11', '52', '2,719', '47', '25674826', '825', 'Kangsu Kim', 'KARMA082@proton.me', '0009-0003-3133-8151', 'Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.', 'H(8,11)', '25508474', '113'],
    'SUMMARY_KO.md': ['85,118', '1,791', '52', '2,719', 'Kangsu Kim', 'KARMA082@proton.me', '0009-0003-3133-8151'],
    'CITATION.cff': ['given-names: Kangsu', 'KARMA082@proton.me', '0009-0003-3133-8151'],
}
# (document, old, new, expected complaint) for --force-fail
DOC_PLANTS = [
    ('README.md', '1,791', '9,998', 'README.md lacks: 1,791'),
    ('MANUSCRIPT.md', '25508474', '25508478', 'MANUSCRIPT.md lacks: 25508474'),
    ('MANUSCRIPT.tex', '2,719', '9,999', 'MANUSCRIPT.tex lacks: 2,719'),
    ('SUMMARY_KO.md', '52', '58', 'SUMMARY_KO.md lacks: 52'),
    ('CITATION.cff', '0009-0003-3133-8151', '0009-0003-3133-8158', 'CITATION.cff lacks: 0009-0003-3133-8151'),
]
DEFINITIONS = 'src/DisjointGolomb/Definitions.lean'
TARGET = 'src/DisjointGolomb/GeneralTheorems.lean'
CHECKER_PLANTS = [('mark', 'A'), ('missing-ruler', 'A'), ('outside', 'A'), ('repeated-ruler', 'A'), ('transcription', 'A'), ('partition', 'B'), ('seed', 'B'), ('value', 'C'), ('record', 'D'), ('counts', 'D'), ('weights', 'E'), ('new-record', 'H'), ('new-weight', 'H'), ('small', 'F'), ('rulers', 'G')]
SEARCH = ('rulers', 'answer', 'budget')
WEAKEN = ('src/DisjointGolomb/Main.lean', 'theorem H_8_11_le_93 {N : Nat} (h : IsH 8 11 N) : N \u2264 93 :=', 'theorem H_8_11_le_93 {N : Nat} (h : IsH 8 11 N) : N \u2264 94 := Nat.le_succ_of_le <|', 'H_8_11_le_93')
IGNORED_TOP = {'.lake', 'lake-manifest.json', '.git'}
IGNORED_ANY = {'__pycache__'}

# words that must not occur in Lean code (comments and strings removed first)
FORBIDDEN = re.compile(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|opaque|extern|implemented_by'
                       r'|csimp|unsafeCast|lcProof|elab|elab_rules|run_cmd|run_tac|run_meta|run_elab|initialize'
                       r'|addDecl|decreasing_by|termination_by|Classical|propext|funext|Quot|Quotient'
                       r'|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|debug)\b|#\w+')
MACRO_WORDS = re.compile(r'\b(macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix)\b')
MACRO_MODULES = {'DisjointGolomb.Foundations.Arithmetic'}
OPTIONS = {'autoImplicit false', 'genCtorIdx false', 'genInjectivity false', 'maxRecDepth 100000', 'synthInstance.maxSize 1024'}
# opaque constants of the core library reached only from the expansion functions of tactic macros;
# they are not axioms and no theorem depends on them
CORE_OPAQUE = {'Lean.Macro.MethodsRefPointed', 'Lean.Syntax.getHeadInfo?', 'Lean.Syntax.getTailPos?'}
STANDARD = set('ast hashlib itertools json os re shutil subprocess sys tempfile time traceback'.split())

# text hygiene (step 3).  Besides printable ASCII and the line feed, only characters of these Unicode
# blocks may occur: Latin-1 letters and signs (without the soft hyphen), Latin extended-A (for names),
# combining marks, Greek, Latin extended additional, punctuation (without the zero-width, bidirectional and line-separator characters),
# super- and subscripts, letterlike symbols, arrows, mathematical operators, technical and geometric
# symbols, mathematical alphanumerics.
ALLOWED = [(0x00A1, 0x00AC), (0x00AE, 0x00FF), (0x0100, 0x017F), (0x0300, 0x036F), (0x0370, 0x03FF),
           (0x1E00, 0x1EFF), (0x2010, 0x2027), (0x2030, 0x205E), (0x2070, 0x209F), (0x2100, 0x214F), (0x2190, 0x23FF),
           (0x25A0, 0x25FF), (0x27C0, 0x27FF), (0x2900, 0x2AFF), (0x1D400, 0x1D7FF)]
DISALLOWED = re.compile('[^\n\x20-\x7e' + ''.join('\\U%08x-\\U%08x' % r for r in ALLOWED) + ']')
NOT_ASCII = re.compile('[^\n\x20-\x7e]')
BINARY = {'MANUSCRIPT.pdf'}
ASCII_ONLY = {'verify.py', 'lakefile.toml', 'lean-toolchain', '.gitattributes', 'SHA256SUMS.txt', 'LICENSE'}
# SUMMARY_KO.md may also contain Hangul (syllables, jamo, compatibility jamo)
KOREAN = {'SUMMARY_KO.md', 'records/README_KO.md'}
DISALLOWED_KO = re.compile('[^\n\x20-\x7e\u1100-\u11ff\u3130-\u318f\uac00-\ud7a3' + ''.join('\\U%08x-\\U%08x' % r for r in ALLOWED) + ']')
FILE_NAME = re.compile(r'^[A-Za-z0-9_.-]+(/[A-Za-z0-9_.-]+)*$')
DIAGNOSTIC = re.compile(r'(?im)(?:^|:\d+:\d+:\s*)(warning|error):')




class Fail(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Fail(why)


def say(text):
    sys.stdout.write(str(text).encode('ascii', 'backslashreplace').decode('ascii') + '\n')
    sys.stdout.flush()


def short(text, width=300):
    return ' '.join(str(text).split())[:width] or '(no output)'


def seconds():
    return time.monotonic_ns() // 1000000000


def run(cmd, cwd=ROOT, limit=3600, out=None, extra=None):
    env = dict(os.environ)
    env['LEAN_ABORT_ON_PANIC'] = '1'
    env['PYTHONDONTWRITEBYTECODE'] = '1'
    env.update(extra or {})
    flags = getattr(subprocess, 'BELOW_NORMAL_PRIORITY_CLASS', 0)
    try:
        if out is not None:
            with open(out, 'wb') as sink:
                p = subprocess.run(cmd, cwd=cwd, env=env, creationflags=flags, stdout=sink, stderr=subprocess.PIPE, timeout=limit,
                                   encoding='utf-8', errors='replace')
        else:
            p = subprocess.run(cmd, cwd=cwd, env=env, creationflags=flags, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=limit, encoding='utf-8', errors='replace')
    except subprocess.TimeoutExpired:
        raise Fail('did not finish within %d s: %s' % (limit, os.path.basename(cmd[0])))
    except OSError as e:
        raise Fail('cannot start %s: %s' % (cmd[0], e))
    return p.returncode, p.stdout or '', p.stderr or ''


# ---------------------------------------------------------------- files

def rel(path, base=ROOT):
    return os.path.relpath(path, base).replace(os.sep, '/')


def tree(base=ROOT):
    """All package files (relative path -> bytes), without .git/, .lake/, lake-manifest.json, __pycache__."""
    files = {}
    for dirpath, dirnames, filenames in os.walk(base):
        r = rel(dirpath, base)
        if r == '.':
            dirnames[:] = [d for d in dirnames if d not in IGNORED_TOP and d not in IGNORED_ANY]
            filenames = [f for f in filenames if f not in IGNORED_TOP]
        else:
            dirnames[:] = [d for d in dirnames if d not in IGNORED_ANY]
        dirnames.sort()
        for f in sorted(filenames):
            path = os.path.join(dirpath, f)
            with open(path, 'rb') as h:
                files[rel(path, base)] = h.read()
    return files


def text_of(data):
    return data.replace(b'\r\n', b'\n').decode('utf-8')


def check_files(files):
    missing = [f for f in REQUIRED if f not in files]
    need(not missing, 'missing files: %s' % ', '.join(missing))
    need(text_of(files['lean-toolchain']).strip() == TOOLCHAIN, 'lean-toolchain is not %s' % TOOLCHAIN)
    need(text_of(files['.gitattributes']).strip() == '* -text', '.gitattributes is not "* -text"')
    need(text_of(files['lakefile.toml']) == LAKEFILE, 'lakefile.toml differs from the expected text')
    need(text_of(files['LICENSE']).startswith('MIT License'), 'LICENSE is not the MIT license')
    cff = text_of(files['CITATION.cff']).splitlines()
    lost = [ln.strip() for ln in CITATION_LINES if ln not in cff]
    need(not lost, 'CITATION.cff lacks: %s' % ', '.join(lost))
    need(len(files) == LISTED_FILES + 1, '%d files found, expected %d' % (len(files), LISTED_FILES + 1))
    lean = [f for f in files if f.endswith('.lean')]
    return ('%d files (%d Lean), toolchain %s, lakefile without dependencies, CITATION.cff (MIT, %s)'
            % (len(files), len(lean), TOOLCHAIN, DATE))


def check_hashes(files):
    pins = {}
    for line in text_of(files['SHA256SUMS.txt']).splitlines():
        m = re.match(r'^([0-9a-f]{64})  (\S+)$', line)
        need(m is not None, 'SHA256SUMS.txt: bad line %r' % line[:80])
        need(m.group(2) not in pins, 'duplicate checksum entry')
        pins[m.group(2)] = m.group(1)
    listed = set(pins)
    present = set(files) - {'SHA256SUMS.txt'}
    need(listed == present, 'file list differs from SHA256SUMS.txt: extra %s, missing %s'
         % (sorted(present - listed)[:5], sorted(listed - present)[:5]))
    need(len(listed) == LISTED_FILES, 'SHA256SUMS.txt lists %d files, expected %d' % (len(listed), LISTED_FILES))
    crlf = 0
    for f in sorted(present):
        raw = files[f]
        if hashlib.sha256(raw).hexdigest() == pins[f]:
            continue
        lf = raw.replace(b'\r\n', b'\n')
        need(lf != raw and hashlib.sha256(lf).hexdigest() == pins[f], '%s: SHA-256 differs from SHA256SUMS.txt' % f)
        crlf += 1
    extra = ' (%d of them only after CRLF -> LF)' % crlf if crlf else ''
    return '%d files match SHA256SUMS.txt%s' % (len(present), extra)


def check_clean(files):
    ascii_only = 0
    for f in sorted(files):
        need(FILE_NAME.match(f) is not None, '%r: file name outside [A-Za-z0-9_.-]' % f)
        raw = files[f]
        if f in BINARY:
            # the compiled manuscript: a PDF file (header, end-of-file marker, no embedded files or scripts)
            need(raw.startswith(b'%PDF-1.') and raw.rstrip().endswith(b'%%EOF'), '%s: not a complete PDF file' % f)
            need(not re.search(rb'/(JavaScript|JS|EmbeddedFile|Launch|URI)\b', raw),
                 '%s: PDF with scripts, links or embedded files' % f)
            continue
        need(not raw.startswith(b'\xef\xbb\xbf'), '%s: byte order mark' % f)
        try:
            text = raw.decode('utf-8')
        except UnicodeDecodeError as e:
            raise Fail('%s: not UTF-8 text (byte %d)' % (f, e.start))
        need(text.endswith('\n'), '%s: does not end with a line break' % f)
        if '\r' in text:
            need(text.count('\r') == text.count('\r\n') == text.count('\n'), '%s: mixed line endings or bare CR' % f)
            text = text.replace('\r\n', '\n')
        m = (DISALLOWED_KO if f in KOREAN else DISALLOWED).search(text)
        if m is not None:
            code = ord(m.group())
            kind = 'control character' if code < 0x20 or 0x7f <= code < 0xa0 else 'character outside the allowed blocks'
            raise Fail('%s:%d: %s U+%04X' % (f, text.count('\n', 0, m.start()) + 1, kind, code))
        if f in ASCII_ONLY or f.endswith(('.json', '.py', '.c', '.h', '.cpp', '.log', '.txt')) and f != 'STATEMENTS.txt':
            m = NOT_ASCII.search(text)
            need(m is None, '%s: non-ASCII character in an ASCII-only file (U+%04X)' % (f, ord(m.group()) if m else 0))
            ascii_only += 1
    return ('%d text files: UTF-8 without byte order mark, one line-ending style, no control or invisible '
            'characters, non-ASCII only from %d Unicode ranges of mathematical text, ASCII file names, %d ASCII-only '
            'files; %d PDF file' % (len(files) - len(BINARY), len(ALLOWED), ascii_only, len(BINARY)))


# ---------------------------------------------------------------- Lean sources

def strip(text):
    """Remove comments (nested) and string literals."""
    out, depth, i = [], 0, 0
    string = re.compile(r'"(\\.|[^"\\])*"', re.S)
    while i < len(text):
        if text.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth:
            closed = text.startswith('-/', i)
            depth, i = depth - closed, i + 1 + closed
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            m = string.match(text, i)
            need(m is not None, 'unterminated string literal')
            i = m.end()
        else:
            out.append(text[i])
            i += 1
    need(depth == 0, 'unterminated comment')
    return ''.join(out)


def lean_modules(files):
    mods = {}
    for f in files:
        if f.endswith('.lean') and f.startswith('src/'):
            mods[f[4:-5].replace('/', '.')] = text_of(files[f])
    return mods


def imports_of(code):
    return re.findall(r'^\s*import\s+(\S+)\s*$', code, re.M)


def topo(mods):
    order, state = [], {}

    def visit(m, trail):
        if state.get(m) == 2:
            return
        need(state.get(m) != 1, 'import cycle: %s' % ' -> '.join(trail + [m]))
        state[m] = 1
        for d in imports_of(strip(mods[m])):
            need(d in mods, '%s: import %s is not a module of the package' % (m, d))
            visit(d, trail + [m])
        state[m] = 2
        order.append(m)
    for m in sorted(mods):
        visit(m, [])
    return order


def check_static(files):
    mods = lean_modules(files)
    need(PKG in mods and PKG + '.Main' in mods, 'root module or main module missing')
    kernel = 0
    for name in sorted(mods):
        code = strip(mods[name])
        word = FORBIDDEN.search(code)
        need(word is None, '%s: forbidden word %s' % (name, word.group() if word else ''))
        if name not in MACRO_MODULES:
            word = MACRO_WORDS.search(code)
            need(word is None, '%s: forbidden word %s' % (name, word.group() if word else ''))
        for option in re.findall(r'set_option\s+(\S+\s+\S+)', code):
            need(option in OPTIONS, '%s: option not allowed: %s' % (name, option))
        for target in imports_of(code):
            need(target.startswith(PKG + '.') and target in mods, '%s: import outside the package: %s' % (name, target))
        kernel += len(re.findall(r'\bdecide \+kernel\b', code))
    order = topo(mods)
    reached, stack = set(), [PKG]
    while stack:
        m = stack.pop()
        if m not in reached:
            reached.add(m)
            stack += imports_of(strip(mods[m]))
    need(reached == set(mods), 'modules not imported by the root: %s' % sorted(set(mods) - reached)[:5])
    native = [f for f in files if f.endswith(('.c', '.h'))]
    for f in native:
        word = re.search(r'\b(float|double)\b|\b\d+\.\d', re.sub(r'/\*.*?\*/', '', text_of(files[f]), flags=re.S))
        need(word is None, '%s: floating-point type or constant' % f)
    return ('%d modules, no forbidden words, imports only inside the package, options from a list of %d, '
            '%d kernel computations `decide +kernel`%s' % (len(order), len(OPTIONS), kernel,
                                                          ', %d C files without floating point' % len(native) if native else ''))


# ---------------------------------------------------------------- Python

def float_ops(source):
    found = []
    kinds = ('fl' + 'oat', 'com' + 'plex')
    for node in ast.walk(ast.parse(source)):
        if (isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div)
                or isinstance(node, ast.Constant) and type(node.value).__name__ in kinds
                or isinstance(node, ast.Name) and node.id in kinds):
            found.append(node.lineno)
    return found


def check_python(files):
    py = {f: text_of(d) for f, d in files.items() if f.endswith('.py')}
    total = 0
    for f in sorted(py):
        for node in ast.walk(ast.parse(py[f])):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else \
                [node.module or ''] if isinstance(node, ast.ImportFrom) else []
            for name in names:
                need(name.split('.')[0] in STANDARD, '%s: non-standard import %s' % (f, name))
        lines = float_ops(py[f])
        need(not lines, '%s: floating-point operations at lines %s' % (f, lines[:5]))
        total += len(lines)
    return '%d Python files, standard library only, FloatOps=%d' % (len(py), total)


def checker(plant=None):
    cmd = [sys.executable, '-I', '-B', '-X', 'utf8', os.path.join('check', 'integer_check.py')]
    if RECORDS_ONLY:
        cmd += ['--records-only']
    if plant:
        cmd += ['--plant', plant]
    code, out, err = run(cmd, limit=3600)
    return code, out, err


def check_checker():
    expected = RECORD_CHECKS if RECORDS_ONLY else CHECKER_CHECKS
    code, out, err = checker()
    need(code == 0 and 'BAD=0' in out and 'FloatOps=0' in out and 'EXIT=0' in out,
         'integer checker failed: ' + short(err or out[-600:]))
    m = re.search(r'^CHECKS=(\d+)$', out, re.M)
    need(m is not None and int(m.group(1)) == expected, 'integer checker: CHECKS differs from %d' % expected)
    return 'check/integer_check.py: %d rows, CHECKS=%d, BAD=0, FloatOps=0, EXIT=0' % (
        len(re.findall(r'^[A-J] ', out, re.M)), expected)


def has(text, word):
    """`word` occurs in `text`; a word that starts or ends with a digit must not touch further digits."""
    left = r'(?<![0-9])(?<![0-9][,.])' if word[:1].isdigit() else ''
    right = r'(?![0-9])(?![,.][0-9])' if word[-1:].isdigit() else ''
    return re.search(left + re.escape(word) + right, text) is not None


def table_names(text, heading):
    """Theorem names in the first column of the table under the first heading starting with `heading`."""
    i = text.find('\n' + heading)
    if i < 0:
        return []
    j = text.find('\n## ', i + 1)
    return re.findall(r'^\| `([A-Za-z0-9_]+)` \|', text[i:j if j > 0 else len(text)], re.M)


def check_docs(files):
    for name, wanted in DOC_PINS.items():
        text = text_of(files[name])
        flat = ' '.join(text.replace('{,}', ',').replace('\\,', ' ').replace('$', '').split())
        missing = [w for w in wanted if not has(flat, w)]
        need(not missing, '%s lacks: %s' % (name, ', '.join(missing)))
    source = '\n'.join(strip(text_of(blob)) for name, blob in files.items()
                       if name.startswith('src/') and name.endswith('.lean'))
    declared = re.findall(r'(?m)^\s*theorem\s+(\w+)', source)
    need(len(PUBLIC) == len(set(PUBLIC)) == 47 and all(declared.count(n) == 1 for n in PUBLIC),
         'public theorem missing or duplicated in Lean sources')
    for i, bound in [(9, 135), (10, 138), (11, 148)]:
        decl = 'has_%d_13_%d' % (i, bound)
        goal = 'HasDGR %d 13 %d' % (i, bound)
        need('theorem %s : %s :=' % (decl, goal) in source and
             'theorem DisjointGolomb.%s : DisjointGolomb.%s\n' % (decl, goal) in text_of(files['STATEMENTS.txt']),
             'wrong witness statement for ' + decl)
    for name in DOC_PINS:
        flat = ' '.join(text_of(files[name]).split())
        wanted = {'README.md': '132..135', 'MANUSCRIPT.tex': r'132\le H(9,13)\le 135',
                  'CITATION.cff': '132 <= H(9,13) <= 135'}.get(name, '132 \u2264 H(9,13) \u2264 135')
        need(wanted in flat, '%s: incorrect H(9,13) range' % name)
    readme = text_of(files['README.md'])
    order = re.findall(r'^theorem %s\.(\S+) :' % PKG, text_of(files['STATEMENTS.txt']), re.M)
    for where, got in (('README.md table', table_names(readme, '## Theorems')), ('STATEMENTS.txt', order)):
        k = next((i for i in range(min(len(got), len(PUBLIC))) if got[i] != PUBLIC[i]), min(len(got), len(PUBLIC)))
        need(got == PUBLIC, 'theorem order in %s differs from PUBLIC at position %d (%s)'
             % (where, k + 1, got[k] if k < len(got) else '<end>'))
    return ('%d documents carry the pinned numbers and sources (%d entries); %d theorems in the same order in '
            'README.md and STATEMENTS.txt' % (len(DOC_PINS), sum(map(len, DOC_PINS.values())), len(PUBLIC)))


def check_tex(files):
    """Structure of MANUSCRIPT.tex: braces, environments, math signs, citations and labels."""
    text = re.sub(r'(?<!\\)%.*', '', text_of(files['MANUSCRIPT.tex']))
    need(text.count('\\begin{document}') == 1 == text.count('\\end{document}'), 'MANUSCRIPT.tex: document environment')
    body = re.sub(r'\\begin\{verbatim\}.*?\\end\{verbatim\}', '', text, flags=re.S)
    stack = []
    for kind, name in re.findall(r'\\(begin|end)\{([a-zA-Z*]+)\}', body):
        if kind == 'begin':
            stack.append(name)
        else:
            need(stack and stack.pop() == name, 'MANUSCRIPT.tex: environment %s' % name)
    need(not stack, 'MANUSCRIPT.tex: open environment %s' % stack[-1:])
    plain = re.sub(r'\\[\\{}$&#_%]', '', body)
    depth = 0
    for ch in plain:
        depth += (ch == '{') - (ch == '}')
        need(depth >= 0, 'MANUSCRIPT.tex: unbalanced braces')
    need(depth == 0 and plain.count('$') % 2 == 0, 'MANUSCRIPT.tex: unbalanced braces or math signs')
    cited = {k for c in re.findall(r'\\cite\{([^}]*)\}', body) for k in c.split(',')}
    listed = re.findall(r'\\bibitem\{([^}]*)\}', body)
    need(cited == set(listed) and len(listed) == len(set(listed)), 'MANUSCRIPT.tex: citations %s' % sorted(cited ^ set(listed)))
    heads = lambda t: [re.sub(r'[^a-z0-9]', '', h.lower()) for h in t]
    md = heads(re.sub(r'^[0-9]+\.\s*', '', h) for h in re.findall(r'^## (.*)$', text_of(files['MANUSCRIPT.md']), re.M))
    tex = heads(re.findall(r'\\section\*?\{(.*)\}', body))
    need([h for h in md if h not in ('abstract', 'references')] == tex, 'MANUSCRIPT.md and MANUSCRIPT.tex: different sections')
    return '%d environments, %d references, the same %d sections as MANUSCRIPT.md' % (
        len(re.findall(r'\\begin\{', body)), len(listed), len(tex))


# ---------------------------------------------------------------- toolchain

class Tools:
    lake = None
    bin = None
    export = None
    checker = None
    nanoda = None


T = Tools()


def find_lake():
    elan = os.path.join(os.path.expanduser('~'), '.elan', 'bin')
    for cand in (shutil.which('lake', path=elan), shutil.which('lake')):
        if cand:
            return cand
    raise Fail('lake not found (install elan: https://github.com/leanprover/elan)')


def find_tool(env, names):
    if os.environ.get(env):
        path = os.environ[env]
        need(os.path.isfile(path), '%s=%s is not a file' % (env, path))
        return path
    for name in names:
        for cand in (shutil.which(name, path=T.bin), shutil.which(name)):
            if cand:
                return cand
    return None


def check_toolchain():
    T.lake = find_lake()
    code, out, err = run([T.lake, 'env', 'lean', '--version'], limit=1800)
    need(code == 0 and ('version %s' % LEAN_VERSION) in out, 'Lean %s not active: %s' % (LEAN_VERSION, short(err or out)))
    code, out, err = run([T.lake, 'env', 'lean', '--print-prefix'], limit=600)
    need(code == 0 and out.strip(), 'lean --print-prefix failed: ' + short(err))
    T.bin = os.path.join(out.strip(), 'bin')
    T.export = find_tool('LEANEXPORT', ['leanexport', 'lean4export'])
    T.checker = find_tool('LEANCHECKER', ['leanchecker'])
    T.nanoda = find_tool('NANODA', ['nanoda_bin', 'nanoda'])
    found = ['leanexport' if T.export else 'leanexport MISSING', 'leanchecker' if T.checker else 'leanchecker MISSING',
             'nanoda' if T.nanoda else 'nanoda MISSING']
    return 'Lean %s via %s; %s' % (LEAN_VERSION, os.path.basename(T.lake), ', '.join(found))


def check_diagnostics(text, module):
    """Lean diagnostics are `warning:`/`error:` at the start of a line or after `file:line:col:`."""
    m = DIAGNOSTIC.search(text)
    if m is not None:
        a, b = text.rfind('\n', 0, m.start()) + 1, text.find('\n', m.end())
        raise Fail('lake build %s printed a diagnostic: %s' % (module, short(text[a:b if b >= 0 else len(text)])))
    return 'no diagnostics'


def build(base, modules=None):
    files = tree(base)
    mods = lean_modules(files)
    order = topo(mods)
    if modules is not None:
        order = [m for m in order if m in modules]
        need(len(order) == len(modules), 'module to build not found')
    built = 0
    for m in order:
        code, out, err = run([T.lake, 'build', '+%s:olean' % m], cwd=base, limit=7200)
        text = out + '\n' + err
        need(code == 0, 'lake build %s failed: %s' % (m, short(text[-1500:], 1500)))
        check_diagnostics(text, m)
        built += len(re.findall(r'Built %s\b' % re.escape(m), text))
    return order, built


def check_build():
    order, built = build(ROOT)
    return '%d modules, one `lake build +Module:olean` at a time in import order (%d rebuilt now)' % (len(order), built)


def check_print_axioms(base, tmp, names, root=PKG):
    q = os.path.join(tmp, 'Axioms.lean')
    with open(q, 'w', encoding='utf-8', newline='\n') as f:
        f.write('import %s\n' % root + ''.join('#print axioms %s\n' % n for n in names))
    code, out, err = run([T.lake, 'env', 'lean', q], cwd=base, limit=1800)
    need(code == 0, '#print axioms failed: ' + short(err or out))
    clean = re.findall(r"'([^']+)' does not depend on any axioms", out)
    dirty = [ln for ln in out.splitlines() if 'depends on axioms' in ln]
    need(sorted(clean) == sorted(names), '#print axioms: %d theorem(s) depend on axioms: %s'
         % (len(names) - len(clean), short(' '.join(dirty), 200)))
    return '%d public theorems: does not depend on any axioms' % len(names)


def check_all_axioms(tmp):
    with open(os.path.join(ROOT, 'tools', 'AllAxioms.lean'), encoding='utf-8') as f:
        source = f.read().replace('PACKAGE', PKG)
    q = os.path.join(tmp, 'AllAxioms.lean')
    write(q, source)
    code, out, err = run([T.lake, 'env', 'lean', q], limit=3600)
    need(code == 0, '#print axioms failed: ' + short(err or out))
    clean, other = out.count(' does not depend on any axioms'), out.count(' depends on axioms')
    need(other == 0 and clean == SCAN_PINS['decls'], '#print axioms: %d declarations without axioms, %d with axioms, '
         'expected %d and 0' % (clean, other, SCAN_PINS['decls']))
    return '`#print axioms` on all %s declarations: does not depend on any axioms' % '{:,}'.format(clean)


def scan(base, tmp, roots=(PKG,)):
    names, tops = os.path.join(tmp, 'names.txt'), os.path.join(tmp, 'tops.txt')
    code, out, err = run([T.lake, 'env', 'lean', '--run', os.path.join('tools', 'AxiomScan.lean'), names, tops]
                         + list(roots), cwd=base, limit=3600)
    m = re.search(r'^SCAN (.*)$', out, re.M)
    need(m is not None, 'axiom scan did not finish: ' + short(err or out))
    got = dict((k, int(v)) for k, v in re.findall(r'(\w+)=(\d+)', m.group(1)))
    bad = re.findall(r'^BAD .*$', out, re.M)
    need(code == 0 and got.get('bad') == 0 and got.get('axioms') == 0,
         'axiom scan: %s; %s' % (m.group(1), '; '.join(bad[:4])))
    return got, names, tops


def check_scan(tmp):
    got, names, tops = scan(ROOT, tmp)
    need(got == SCAN_PINS, 'axiom scan counts differ from the pinned values: %s' % got)
    return ('%d modules, %s declarations (%s theorems) traced directly, %d compiler auxiliaries left out, '
            '%s constants reached, 0 axioms' % (got['modules'], '{:,}'.format(got['decls']),
                                                 '{:,}'.format(got['theorems']), got['aux'], '{:,}'.format(got['reach'])))


def statements(base):
    code, out, err = run([T.lake, 'env', 'lean', '--run', os.path.join('tools', 'Statements.lean'), PKG]
                         + PUBLIC_NAMES, cwd=base, limit=1800)
    need(code in (0, 1) and 'STATEMENTS ' in out, 'statement tool failed: ' + short(err or out))
    return out.replace('\r\n', '\n')


def check_statements(base=ROOT, lock=None):
    out = statements(base)
    if lock is None:
        with open(os.path.join(ROOT, 'STATEMENTS.txt'), 'rb') as f:
            lock = text_of(f.read())
    if out != lock:
        a, b = out.splitlines(), lock.splitlines()
        i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
        where = [ln for ln in a[:i + 1] if ln.startswith(('theorem ', 'def ', 'inductive '))]
        raise Fail('statements differ from STATEMENTS.txt at line %d (%s): %s'
                   % (i + 1, where[-1].split(' :')[0] if where else '?', short(a[i] if i < len(a) else '<end>', 160)))
    m = re.search(r'^STATEMENTS (.*)$', out, re.M)
    got = dict((k, int(v)) for k, v in re.findall(r'(\w+)=(\d+)', m.group(1)))
    need(got == STMT_PINS, 'statement counts differ: %s' % got)
    return ('%d public theorems equal STATEMENTS.txt; their statements use %d definitions (def %d, inductive %d), '
            'in %d modules' % (got['theorems'], got['definitions'], got['def'], got['inductive'], got['modules']))


# ---------------------------------------------------------------- export, leanchecker, nanoda

def bare(name):
    return name.replace('\u00ab', '').replace('\u00bb', '')


def entries(path):
    table = {0: ''}
    with open(path, encoding='utf-8') as f:
        for line in f:
            if not line.strip():
                continue
            rec = json.loads(line)
            if 'in' in rec:
                part = rec.get('str') or rec['num']
                table[rec['in']] = (table[part['pre']] + '.' + str(part.get('str', part.get('i')))).lstrip('.')
                continue
            for kind in ('axiom', 'quot', 'def', 'thm', 'opaque', 'inductive'):
                if kind in rec:
                    e = rec[kind]
                    group = e['types'] + e['ctors'] + e['recs'] if kind == 'inductive' else [e]
                    yield kind, [table[x['name']] for x in group]


def export(base, root, names, path):
    code, _, err = run([T.lake, 'env', T.export, root, '--'] + names, cwd=base, out=path, limit=3600)
    need(code == 0 and not err.strip(), 'leanexport failed: ' + short(err))


def count_export(path, names):
    kinds, have, axioms, opaques = {}, set(), [], []
    for kind, group in entries(path):
        kinds[kind] = kinds.get(kind, 0) + 1
        have.update(group)
        if kind == 'axiom':
            axioms += group
        if kind == 'opaque':
            opaques += group
    need(not axioms, 'export contains %d axiom entries: %s' % (len(axioms), ', '.join(axioms[:4])))
    need(set(opaques) <= CORE_OPAQUE, 'export contains opaque constants outside the core list: %s'
         % sorted(set(opaques) - CORE_OPAQUE))
    missing = [n for n in names if bare(n) not in have]
    need(not missing, 'export lacks %d package declarations: %s' % (len(missing), ', '.join(missing[:3])))
    return kinds


def check_export(names_file, tops_file, path):
    with open(names_file, encoding='utf-8') as f:
        names = f.read().splitlines()
    with open(tops_file, encoding='utf-8') as f:
        tops = [t for t in f.read().splitlines() if t]
    names = [n for n in names if n]
    export(ROOT, PKG, tops, path)
    kinds = count_export(path, names)
    return ('%d top names exported; all %s package declarations present, no axiom entries, %s, %s bytes'
            % (len(tops), '{:,}'.format(len(names)), json.dumps(kinds, sort_keys=True), '{:,}'.format(os.path.getsize(path))))


def check_leanchecker(path):
    code, out, err = run([T.checker, '--from-export', path], limit=14400)
    need(code == 0 and 'accepts the solution' in out + err, 'leanchecker rejected the export: ' + short(err or out))
    return 'Lean default kernel accepts the solution'


def check_nanoda(path, want=NANODA_DECLS):
    config = path + '.nanoda.json'
    with open(config, 'w', encoding='utf-8') as f:
        json.dump({'export_file_path': path, 'use_stdin': False, 'num_threads': 2, 'permitted_axioms': [],
                   'unpermitted_axiom_hard_error': True, 'nat_extension': True, 'string_extension': True,
                   'print_success_message': True, 'pp_to_stdout': True}, f)
    code, out, err = run([T.nanoda, config], limit=14400)
    m = re.search(r'Checked (\d+) declarations with no (?:typechecker )?errors', out + err)
    need(code == 0 and m is not None, 'nanoda rejected the export: ' + short(err or out))
    need(want is None or int(m.group(1)) == want, 'nanoda checked %s declarations, expected %s' % (m.group(1), want))
    return 'permitted_axioms [] : %s declarations checked with no errors' % '{:,}'.format(int(m.group(1)))


# ---------------------------------------------------------------- C search

def check_search(mode, plant=None):
    if not SEARCH:
        return 'no C programs'
    cmd = [sys.executable, '-I', '-B', '-X', 'utf8', os.path.join('search', 'run_search.py')] + mode + (['--plant', plant] if plant else [])
    code, out, err = run(cmd, limit=86400)
    m = re.search(r'^CELLS=(\d+) BAD=(\d+)', out, re.M)
    need(code == 0 and m is not None and m.group(2) == '0', 'search rejects: ' + short(err or out[-500:]))
    return out.strip().splitlines()[-2]


def compiler():
    return shutil.which('cc') or shutil.which('clang') or shutil.which('gcc')


# ---------------------------------------------------------------- normal run

class Board:
    def __init__(self):
        self.bad, self.warn, self.start = 0, 0, seconds()

    def step(self, title, check, *args):
        t0 = seconds()
        try:
            words, ok = check(*args), True
        except Fail as e:
            words, ok = str(e), False
        self.bad += not ok
        say('[%s] %-11s %s (%d s)' % ('PASS' if ok else 'FAIL', title, words, seconds() - t0))
        return ok

    def warning(self, title, words):
        self.warn += 1
        say('[WARN] %-11s %s' % (title, words))

    def skip(self, titles):
        self.bad += len(titles)
        say('[FAIL] %s not run because an earlier step failed' % ', '.join(titles))


def normal(tmp, full_search=False):
    board = Board()
    files = tree()
    board.step('files', check_files, files)
    board.step('hashes', check_hashes, files)
    board.step('clean', check_clean, files)
    board.step('static', check_static, files)
    board.step('python', check_python, files)
    board.step('checker', check_checker)
    board.step('docs', check_docs, files)
    board.step('tex', check_tex, files)
    if RECORDS_ONLY:
        say('BAD=%d' % board.bad)
        say('EXIT=%d' % int(bool(board.bad)))
        return int(bool(board.bad))
    if SEARCH and compiler():
        board.step('search', check_search, ['--all'] if full_search else [])
    elif SEARCH:
        board.warning('search', 'no C compiler found: the exclusion programs were NOT run')
    if not board.step('toolchain', check_toolchain):
        board.skip(['build', 'axioms', 'scan', 'statements', 'export', 'leanchecker', 'nanoda'])
    elif not board.step('build', check_build):
        board.skip(['axioms', 'scan', 'statements', 'export', 'leanchecker', 'nanoda'])
    else:
        board.step('axioms', check_print_axioms, ROOT, tmp, PUBLIC_NAMES)
        board.step('all axioms', check_all_axioms, tmp)
        scanned = board.step('scan', check_scan, tmp)
        board.step('statements', check_statements)
        exported = os.path.join(tmp, 'export.ndjson')
        if not T.export:
            board.warning('export', 'leanexport NOT FOUND: leanchecker and nanoda cannot be run (set LEANEXPORT)')
        elif not scanned:
            board.skip(['export', 'leanchecker', 'nanoda'])
        elif board.step('export', check_export, os.path.join(tmp, 'names.txt'), os.path.join(tmp, 'tops.txt'), exported):
            if T.checker:
                board.step('leanchecker', check_leanchecker, exported)
            else:
                board.warning('leanchecker', 'leanchecker NOT FOUND: kernel replay SKIPPED (set LEANCHECKER)')
            if T.nanoda:
                board.step('nanoda', check_nanoda, exported)
            else:
                board.warning('nanoda', 'nanoda_bin NOT FOUND: independent kernel check SKIPPED (set NANODA)')
    code = 0 if board.bad == 0 else 1
    say('total %d s, WARNINGS=%d' % (seconds() - board.start, board.warn))
    say('BAD=%d' % board.bad)
    say('EXIT=%d' % code)
    return code


# ---------------------------------------------------------------- force-fail

PLANTED = """import @PKG@.Main

namespace @PKG@.Planted

axiom plantedAxiom : False

theorem plantedUse : (1 : Nat) = 2 := plantedAxiom.elim

theorem plantedLit : 9173 + 1 = 9174 := rfl

end @PKG@.Planted
"""
PLANTED_SORRY = """import @PKG@.Main

theorem @PKG@.plantedSorry : (1 : Nat) = 2 := sorry
"""
PLANTED_IMPLICIT = """import @PKG@.Main

theorem @PKG@.plantedImplicit (x : \u03b1) : x = x := rfl
"""


def replace_once(text, old, new):
    need(text.count(old) == 1, 'plant site not found exactly once: %r' % old[:60])
    out = text.replace(old, new)
    need(out != text, 'plant changed nothing')
    return out


def attempt(why, check, *args):
    try:
        return False, 'passed anyway: %s' % check(*args)
    except Fail as e:
        return why in str(e), str(e)


def tamper_nat(src, dst):
    with open(src, encoding='utf-8') as f:
        text = f.read()
    need(text.count('"natVal":"9173"') == 1, 'export does not contain the literal 9173 exactly once')
    with open(dst, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text.replace('"natVal":"9173"', '"natVal":"9172"'))


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)


def checker_plant(name, row):
    code, out, _ = checker(name)
    hit = re.search(r'^%s .*?BAD [1-9]' % row, out, re.M)
    need(not (code != 0 and hit), 'integer checker rejects: row %s' % row)
    return 'exit %d, %s' % (code, short(out[-200:], 160))


def force_fail(tmp):
    tally = {'caught': 0, 'missed': 0}
    files = tree()
    say('controls: the honest package must pass the checks that the plants are meant to fail')
    board = Board()
    board.step('files', check_files, files)
    board.step('hashes', check_hashes, files)
    board.step('clean', check_clean, files)
    board.step('static', check_static, files)
    board.step('python', check_python, files)
    board.step('checker', check_checker)
    board.step('docs', check_docs, files)
    board.step('tex', check_tex, files)
    if not RECORDS_ONLY and SEARCH and compiler():
        board.step('search', check_search, ['--small'])
    board.step('diagnostics', check_diagnostics, 'Built %s.error_test\nBuilt pkg/error-test/warning.lean (1s)\n'
               'Build completed successfully.\n' % PKG, 'control')
    if not RECORDS_ONLY and board.step('toolchain', check_toolchain) and board.step('build', check_build):
        board.step('statements', check_statements)
        board.step('scan', check_scan, tmp)
    if board.bad:
        say('the honest package fails a control; plants cannot be told apart')
        say('EXIT=2')
        return 2

    def plant(title, why, check, *args):
        ok, words = attempt(why, check, *args)
        tally['caught' if ok else 'missed'] += 1
        say('[%s] %s -- %s' % ('CAUGHT' if ok else 'MISSED', title, short(words, 170)))

    readme, paper, defs = files['README.md'], files['MANUSCRIPT.md'], files[DEFINITIONS]
    for title, why, change in [
            ('clean: letter outside the allowed blocks (U+0416) in README.md', 'allowed blocks U+0416',
             {'README.md': readme + '\n\u0416\n'.encode('utf-8')}),
            ('clean: zero-width space in the definitions', 'allowed blocks U+200B',
             {DEFINITIONS: defs.replace(b'def ', '\u200bdef '.encode('utf-8'), 1)}),
            ('clean: right-to-left override in MANUSCRIPT.md', 'allowed blocks U+202E',
             {'MANUSCRIPT.md': paper + '\u202e\n'.encode('utf-8')}),
            ('clean: byte order mark in MANUSCRIPT.md', 'byte order mark', {'MANUSCRIPT.md': b'\xef\xbb\xbf' + paper}),
            ('clean: one CRLF line in README.md', 'mixed line endings', {'README.md': readme.replace(b'\n', b'\r\n', 1)}),
            ('clean: file name with a space', 'file name outside', {'check/extra notes.txt': b'x\n'}),
            ('clean: MANUSCRIPT.pdf cut off before its end', 'not a complete PDF',
             {'MANUSCRIPT.pdf': files['MANUSCRIPT.pdf'][:len(files['MANUSCRIPT.pdf']) // 2]}),
            ('clean: script action in MANUSCRIPT.pdf', 'PDF with scripts',
             {'MANUSCRIPT.pdf': files['MANUSCRIPT.pdf'].replace(b'%%EOF', b'/JavaScript\n%%EOF')})]:
        plant(title, why, check_clean, dict(files, **change))
    plant('files: CITATION.cff license changed', 'CITATION.cff lacks: license: MIT', check_files,
          dict(files, **{'CITATION.cff': files['CITATION.cff'].replace(b'license: MIT', b'license: Apache-2.0')}))
    flipped = files[TARGET][:-1] + bytes([files[TARGET][-1] ^ 0x01])
    plant('hashes: one byte of %s' % TARGET, TARGET + ': SHA-256 differs', check_hashes, dict(files, **{TARGET: flipped}))
    lean = text_of(files[TARGET])
    for title, why, text in [
            ('static: proof ended by sorry', 'forbidden word sorry', lean + '\ntheorem planted : False := sorry\n'),
            ('static: axiom declaration', 'forbidden word axiom', lean + '\naxiom planted : False\n'),
            ('static: native_decide', 'forbidden word native_decide',
             lean + '\ntheorem planted : 1 = 1 := by native_decide\n'),
            ('static: kernel-check switch', 'forbidden word debug', lean + '\nset_option debug.skipKernelTC true\n'),
            ('static: option outside the list', 'option not allowed', lean + '\nset_option maxHeartbeats 7\n'),
            ('static: import of Mathlib', 'import outside the package', 'import Mathlib\n' + lean)]:
        plant(title, why, check_static, dict(files, **{TARGET: text.encode('utf-8')}))
    chk = files['check/integer_check.py']
    plant('python: floating-point division in the checker', 'floating-point operations', check_python,
          dict(files, **{'check/integer_check.py': chk + b'\nHALF = 1 / 2\n'}))
    for name, old, new, why in DOC_PLANTS:
        text = text_of(files[name])
        need(old in text, 'plant site missing in %s: %s' % (name, old))
        plant('docs: %s, %s -> %s' % (name, old, new), why, check_docs,
              dict(files, **{name: text.replace(old, new).encode('utf-8')}))
    plant('docs: witness bound changed', 'wrong witness statement', check_docs,
          dict(files, **{'STATEMENTS.txt': files['STATEMENTS.txt'].replace(b'HasDGR 9 13 135', b'HasDGR 9 13 134')}))
    rows = text_of(files['README.md']).split('\n')
    i = rows.index(next(r for r in rows if r.startswith('| `%s` |' % PUBLIC[0])))
    plant('docs: two rows of the README.md table swapped', 'order in README.md table differs', check_docs,
          dict(files, **{'README.md': '\n'.join(rows[:i] + [rows[i + 1], rows[i]] + rows[i + 2:]).encode('utf-8')}))
    tex = text_of(files['MANUSCRIPT.tex'])
    plant('tex: closing brace removed', 'MANUSCRIPT.tex', check_tex,
          dict(files, **{'MANUSCRIPT.tex': tex.replace('\\section{Introduction}', '\\section{Introduction', 1).encode('utf-8')}))
    plant('build: Lean warning line in lake output', 'printed a diagnostic', check_diagnostics,
          'Built %s.Main\nwarning: ././src/%s/Main.lean:3:0: unused variable\n' % (PKG, PKG), 'test')
    for name, row in CHECKER_PLANTS:
        if RECORDS_ONLY and row in ('F', 'G'):
            continue
        plant('checker: planted fault %s' % name, 'integer checker rejects: row %s' % row, checker_plant, name, row)
    if RECORDS_ONLY:
        return plant_summary(tally)
    if SEARCH and compiler():
        for name in SEARCH:
            plant('search: planted fault %s' % name, 'search rejects', check_search, ['--small'], name)
    # Lean plants in a copy of the package (with its build folder)
    copy = os.path.join(tmp, 'pkg')
    shutil.copytree(ROOT, copy, ignore=shutil.ignore_patterns('__pycache__', '.git'))
    place, old, new, victim = WEAKEN
    source = os.path.join(copy, *place.split('/'))
    with open(source, encoding='utf-8') as f:
        weak = replace_once(f.read().replace('\r\n', '\n'), old, new)
    write(source, weak)
    write(os.path.join(copy, 'src', PKG, 'Planted.lean'), PLANTED.replace('@PKG@', PKG))

    def weak_lock():
        build(copy, [place[4:-5].replace('/', '.'), PKG])
        return check_statements(copy)
    plant('statements: %s weakened (compiles)' % victim, '(theorem %s.%s)' % (PKG, victim), weak_lock)
    try:
        build(copy, [PKG + '.Planted'])
        planted_ok = True
    except Fail as e:
        planted_ok = False
        say('[MISSED] planted module did not compile, axiom plants have no target: %s' % short(e))
        tally['missed'] += 1
    if planted_ok:
        sub = os.path.join(tmp, 'planted')
        os.makedirs(sub)
        plant('#print axioms: theorem using a declared axiom', 'depend on axioms', check_print_axioms, copy, sub,
              [PKG + '.Planted.plantedUse'], PKG + '.Planted')
        plant('scan: theorem using a declared axiom', 'BAD axiom', lambda: scan(copy, sub, (PKG, PKG + '.Planted'))[0])
        if T.export:
            ax, lit = os.path.join(tmp, 'axiom.ndjson'), os.path.join(tmp, 'lit.ndjson')
            export(copy, PKG + '.Planted', [PKG + '.Planted.plantedUse'], ax)
            export(copy, PKG + '.Planted', [PKG + '.Planted.plantedLit'], lit)
            plant('export: axiom entry', 'axiom entries', count_export, ax, [PKG + '.Planted.plantedUse'])
            if T.nanoda:
                plant('nanoda: export with an axiom', 'nanoda rejected', check_nanoda, ax, None)
            controls = []
            if T.checker:
                controls.append(check_leanchecker(lit))
            if T.nanoda:
                controls.append(check_nanoda(lit, None))
            say('control: untampered literal export accepted (%s)' % '; '.join(controls))
            bad_lit = os.path.join(tmp, 'lit_bad.ndjson')
            tamper_nat(lit, bad_lit)
            if T.checker:
                plant('leanchecker: literal 9173 -> 9172 in the export', 'leanchecker rejected', check_leanchecker, bad_lit)
            if T.nanoda:
                plant('nanoda: literal 9173 -> 9172 in the export', 'nanoda rejected', check_nanoda, bad_lit, None)
        else:
            say('[WARN] leanexport not found: export plants skipped')
    write(os.path.join(copy, 'src', PKG, 'PlantedSorry.lean'), PLANTED_SORRY.replace('@PKG@', PKG))
    plant('build: theorem proved by sorry (warningAsError)', 'declaration uses `sorry`', build, copy,
          [PKG + '.PlantedSorry'])
    write(os.path.join(copy, 'src', PKG, 'PlantedImplicit.lean'), PLANTED_IMPLICIT.replace('@PKG@', PKG))
    plant('build: auto-bound implicit (autoImplicit=false)', 'autoImplicit` option is set to `false', build, copy,
          [PKG + '.PlantedImplicit'])
    return plant_summary(tally)


def plant_summary(tally):
    total = tally['caught'] + tally['missed']
    code = 1 if tally['missed'] == 0 else 3
    say('PLANTS=%d CAUGHT=%d MISSED=%d' % (total, tally['caught'], tally['missed']))
    say('FloatOps=0')
    say('EXIT=%d' % code)
    return code


def main(argv):
    global RECORDS_ONLY
    RECORDS_ONLY = '--records-only' in argv
    if RECORDS_ONLY:
        argv = list(argv)
        argv.remove('--records-only')
        if '--search' in argv:
            return 2
        say('RECORDS ONLY: no search, Lean build or kernel replay')
    if argv not in ([], ['--force-fail'], ['--search'] if SEARCH else []):
        say(__doc__)
        return 2
    tmp = tempfile.mkdtemp(prefix='verify_')
    try:
        return force_fail(tmp) if argv == ['--force-fail'] else normal(tmp, argv == ['--search'])
    except Exception as e:
        if not isinstance(e, Fail):
            say(traceback.format_exc())
        say('stopped: %s' % e)
        say('EXIT=2')
        return 2
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
