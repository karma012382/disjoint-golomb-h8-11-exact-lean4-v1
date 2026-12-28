# disjoint-golomb-h8-11-exact-lean4 (v1.1)

**Version 1.1.0 · Disjoint Golomb rulers. Lean 4 proofs of the upper bounds and exhaustive searches for the lower bounds**

Nine disjoint Golomb rulers with 12 marks need `{1,…,113}`, and eight with 11 marks need `{1,…,93}`.
Kløve defined `H(I,J)` as the least `N` such that `{1,…,N}` contains `I` pairwise disjoint Golomb
rulers with `J` marks each. Table II of Xiu, Fan and Liang (arXiv:1405.4535) lists upper bounds,
among them `H(8,11) ≤ 94`, `H(8,12) ≤ 109`, `H(9,12) ≤ 115`, `H(8,13) ≤ 130`, `H(9,13) ≤ 135` and
`H(10,13) ≤ 141` ("Exact values of H(I, J) are in bold"; these are not). Y. Shmalo
(doi:10.5281/zenodo.25183403) proved `H(9,12) ≥ 109` and lists "Determine H(9, 12), which by
Corollary 2 lies between 109 and 115" as open problem 3. This package determines

- **`H(8,11) = 93`**, `H(8,12) = 108`, **`H(9,12) = 113`**, `H(8,13) = 128`,
- `H(5,14) = 136`, `H(6,14) = 141`, `H(7,14) = 144`, `H(8,14) = 148`, `H(9,14) = 152`,
- `H(2,15) = 153`, `H(3,15) = 157`, `H(4,15) = 159`, `H(5,15) = 163`, `H(6,15) = 165`, `H(7,15) = 169`,

and gives `132 ≤ H(9,13) ≤ 135` and `135 ≤ H(10,13) ≤ 138`. Every upper bound is an explicit family
checked by the Lean kernel. The values for `J ≤ 8`, known from Kløve and Shearer, and the regular tails
`H(I,J) = I·J` for `J = 9, …, 13` are proved in Lean without hypotheses.
The lower bounds above `I·J` for `J ≥ 9` use exhaustive search. The 63 original exclusions use two C programs.
For `(9,13,131)` the programs are `search_matrix.c` and `dgr5.cpp`. The Lean theorem
`H_8_11_eq_93` and the theorems ending in `_of_excluded` take the relevant original exclusions as explicit
hypotheses (`¬ HasDGR I J (N−1)`).

**Author:** Kangsu Kim (KΛRMA Research), ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151),
KARMA082@proton.me. 2026-12-28. **License:** MIT (see `LICENSE`).

**AI-assisted research disclosure:** Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

The eight disjoint 11-mark Golomb rulers in `{1,…,93}` (unused: 37, 45, 46, 51, 54):

```
1 16 18 28 34 39 47 48 84 87 91
2 10 19 42 52 55 66 67 71 73 93
3 23 27 29 30 41 60 70 75 83 92
4 12 22 26 31 33 56 57 69 72 89
5 7 24 25 32 36 58 64 74 79 88
6 9 14 20 40 44 53 63 65 80 81
8 13 21 43 50 59 61 62 76 82 86
11 15 17 35 38 49 68 77 78 85 90
```

## The values

`H(I,J)` for `9 ≤ J ≤ 15`; for `J ≤ 8` see `column_1` … `column_8` below. Bold: determined here.

| J | I=1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | further |
|---|---|---|---|---|---|---|---|---|---|---|
| 9 | 45 | 46 | 49 | 52 | 54 | 58 | 63 | 72 | 81 | `9I` for `I ≥ 7` |
| 10 | 56 | 59 | 61 | 64 | 67 | 70 | 74 | 80 | 90 | `10I` for `I ≥ 8` |
| 11 | 73 | 75 | 77 | 80 | 82 | 85 | 88 | **93** | 99 | `11I` for `I ≥ 9` |
| 12 | 86 | 89 | 92 | 96 | 98 | 101 | 105 | **108** | **113** | `12I` for `I ≥ 10` |
| 13 | 107 | 108 | 113 | 115 | 118 | 121 | 124 | **128** | 132..135 | `I = 10`: 135..138; `I = 11`: 143..148; `13I` for `I ≥ 12` |
| 14 | 128 | 130 | 132 | 133 | **136** | **141** | **144** | **148** | **152** | `I = 10`: at least 153 |
| 15 | 152 | **153** | **157** | **159** | **163** | **165** | **169** | at least 171 | | |

The values `H(9,11) = 99`, `H(10,12) = 120`, `H(12,13) = 156`, `H(2,14) = 130`, `H(3,14) = 132` and
`H(4,14) = 133` follow from the data of Z. Shao, H. Abdollahzadeh Ahangar and Y. Rao
(doi:10.5281/zenodo.25508474).

The 15 bold entries are the new exact values. The values for `J ≤ 9` and for
`10 ≤ J ≤ 13` with `I ≤ 6` are those of Kløve and Shearer (see Table 1 on
Shearer's page). Those for `I = 7`, `10 ≤ J ≤ 13` appear in Table II of Xiu, Fan and Liang.
We recompute them all. For `I = 1` we have `H(1,J) = G(J) + 1`, where `G(J)` is the
length of an optimal Golomb ruler (OEIS A003022).

The upper bound 135 for `H(9,13)` is stated in Table II of Xiu, Fan and Liang, but the family printed
for it in their Table IV has largest mark 136. An explicit family in `{1,…,135}` is given here.
The family for `H(11,13) ≤ 148` is the one printed in Table IV of Xiu, Fan and Liang.

## Theorems

All statements are about the definitions of `src/DisjointGolomb/Definitions.lean`. `STATEMENTS.txt` holds
the exact text of the 47 selected theorems and of the 11 definitions they use, as printed by Lean.

| Theorem | Statement |
|---|---|
| `family_8_11_93` | `HasDGR 8 11 93`: the family above |
| `H_8_11_eq_93` | if `¬ HasDGR 8 11 92`, then `IsH 8 11 93` |
| `H_8_11_le_93` | `IsH 8 11 N` implies `N ≤ 93` |
| `column_1` | `IsH I 1 I` for every `I ≥ 1` |
| `column_2` | `IsH I 2 (2I)` for every `I ≥ 1` |
| `column_3` | `H(1,3) = 4` and `H(I,3) = 3I` for `I ≥ 2` |
| `column_4` | `H(1,4) = 7`, `H(2,4) = 9`, `H(I,4) = 4I` for `I ≥ 3` |
| `column_5` | `H(1..3,5) = 12, 13, 16`, `H(I,5) = 5I` for `I ≥ 4` |
| `column_6` | `H(1..3,6) = 18, 19, 21`, `H(I,6) = 6I` for `I ≥ 4` |
| `column_7` | `H(1..4,7) = 26, 27, 30, 32`, `H(I,7) = 7I` for `I ≥ 5` |
| `column_8` | `H(1..5,8) = 35, 37, 38, 41, 44`, `H(I,8) = 8I` for `I ≥ 6` |
| `H_9_tail` | `H(I,9) = 9I` for `I ≥ 7` |
| `H_10_tail` | `H(I,10) = 10I` for `I ≥ 8` |
| `H_11_tail` | `H(I,11) = 11I` for `I ≥ 9` |
| `H_12_tail` | `H(I,12) = 12I` for `I ≥ 10` |
| `H_13_tail` | `H(I,13) = 13I` for `I ≥ 12` |
| `column_9_of_excluded` | under 6 exclusions: `H(1..6,9) = 45, 46, 49, 52, 54, 58` and `H(I,9) = 9I` for `I ≥ 7` |
| `column_10_of_excluded` | under 7 exclusions: `H(1..7,10) = 56, 59, 61, 64, 67, 70, 74` and `H(I,10) = 10I` for `I ≥ 8` |
| `column_11_of_excluded` | under 8 exclusions: `H(1..8,11) = 73, 75, 77, 80, 82, 85, 88, 93` and `H(I,11) = 11I` for `I ≥ 9` |
| `column_12_of_excluded` | under 9 exclusions: `H(1..9,12) = 86, 89, 92, 96, 98, 101, 105, 108, 113` and `H(I,12) = 12I` for `I ≥ 10` |
| `H_1_13_of_excluded` | if `¬ HasDGR 1 13 106`, then `H(1,13) = 107` |
| `H_2_13_of_excluded` | if `¬ HasDGR 2 13 107`, then `H(2,13) = 108` |
| `H_3_13_of_excluded` | if `¬ HasDGR 3 13 112`, then `H(3,13) = 113` |
| `H_4_13_of_excluded` | if `¬ HasDGR 4 13 114`, then `H(4,13) = 115` |
| `H_5_13_of_excluded` | if `¬ HasDGR 5 13 117`, then `H(5,13) = 118` |
| `H_6_13_of_excluded` | if `¬ HasDGR 6 13 120`, then `H(6,13) = 121` |
| `H_7_13_of_excluded` | if `¬ HasDGR 7 13 123`, then `H(7,13) = 124` |
| `H_8_13_of_excluded` | if `¬ HasDGR 8 13 127`, then `H(8,13) = 128` |
| `has_9_13_135` | `HasDGR 9 13 135`, so `H(9,13) ≤ 135` |
| `has_10_13_138` | `HasDGR 10 13 138`, so `H(10,13) ≤ 138` |
| `has_11_13_148` | `HasDGR 11 13 148`, so `H(11,13) ≤ 148` |
| `H_1_14_of_excluded` | if `¬ HasDGR 1 14 127`, then `H(1,14) = 128` |
| `H_2_14_of_excluded` | if `¬ HasDGR 2 14 129`, then `H(2,14) = 130` |
| `H_3_14_of_excluded` | if `¬ HasDGR 3 14 131`, then `H(3,14) = 132` |
| `H_4_14_of_excluded` | if `¬ HasDGR 4 14 132`, then `H(4,14) = 133` |
| `H_5_14_of_excluded` | if `¬ HasDGR 5 14 135`, then `H(5,14) = 136` |
| `H_6_14_of_excluded` | if `¬ HasDGR 6 14 140`, then `H(6,14) = 141` |
| `H_7_14_of_excluded` | if `¬ HasDGR 7 14 143`, then `H(7,14) = 144` |
| `H_8_14_of_excluded` | if `¬ HasDGR 8 14 147`, then `H(8,14) = 148` |
| `H_9_14_of_excluded` | if `¬ HasDGR 9 14 151`, then `H(9,14) = 152` |
| `H_1_15_of_excluded` | if `¬ HasDGR 1 15 151`, then `H(1,15) = 152` |
| `H_2_15_of_excluded` | if `¬ HasDGR 2 15 152`, then `H(2,15) = 153` |
| `H_3_15_of_excluded` | if `¬ HasDGR 3 15 156`, then `H(3,15) = 157` |
| `H_4_15_of_excluded` | if `¬ HasDGR 4 15 158`, then `H(4,15) = 159` |
| `H_5_15_of_excluded` | if `¬ HasDGR 5 15 162`, then `H(5,15) = 163` |
| `H_6_15_of_excluded` | if `¬ HasDGR 6 15 164`, then `H(6,15) = 165` |
| `H_7_15_of_excluded` | if `¬ HasDGR 7 15 168`, then `H(7,15) = 169` |

Here `H(I,J) = N` stands for `IsH I J N`.

### The definitions

- `Sidon r`: `a + b = c + d` for marks `a, b, c, d` of `r` implies `{a, b} = {c, d}` (all positive
  differences are distinct, i.e. `r` is a Golomb ruler).
- `IsDGR I J N R`: `R` is a list of `I` lists, each with `J` distinct marks in `{1,…,N}` and `Sidon`,
  pairwise disjoint (`PairDisj`). `HasDGR I J N`: some `R` has `IsDGR I J N R`.
- `IsH I J N`: `N > 0`, `HasDGR I J N`, and `¬ HasDGR I J M` for every `0 < M < N`.

## How the proofs work

**Upper bounds.** Every upper bound has a family (including `has_9_13_135` and `has_11_13_148` in `Bounds/LargeCells.lean`), checked by a Boolean
test that the kernel evaluates (`decide +kernel`); `WitnessChecker.lean` proves the test sound.

**Regular tails.** `H(I,J) ≥ I·J` since the `I·J` marks are distinct. Families of `I₀` rulers that fill
`{1,…,I₀·J}` exactly (`Partitions/`) can be stacked: a filling family for `I₀` and one for `I₁` give one
for `I₀ + I₁`. From seed families for a few consecutive `I` this gives `H(I,J) = I·J` for all larger
`I`.

**Lower bounds in Lean (`J ≤ 8`).** For the cell `(I,J,N−1)`, `Search/Enumeration.lean`
enumerates all rulers. `Search/WeightOrder.lean` proves the search sound using the total weight
as budget. Among `k` missing rulers, the lightest costs at most `1/k` of the remaining budget.

**Lower bounds by exhaustive search (`J ≥ 9`).** For `N−1 ≥ I·J` the C programs use
`D` equal to the total weight minus the `N − 1 − I·J` smallest weights, so the Lean budget
is at least `D`. `search/search_matrix.c` lists the rulers by cost `w(R) − b`, where `b` is the smallest
ruler weight, with budget `D − I·b`. It places mirror images next to each other,
precomputes disjointness among the first rulers as a bit matrix and takes the first member
at an even position, counted from 0. This loses nothing. For `J ≥ 3` no ruler is its own
mirror image, since its first and last gaps would be equal. A mirror pair occupies positions
`2p` and `2p+1`. If the first member of a family is at `2p+1`, then `2p` is absent,
and the reflected family has its first member at `2p`.

`search/search_lists.c` enumerates rulers gap by gap with shifted difference masks and
searches with lists filtered in small pieces, without using mirror symmetry.
The enumerations and the searches are separate. The programs share the weights and `common.h`,
which supplies bit masks and their reflection, input parsing, the table of lengths `G(r)`,
the weight budget `D` and the thread pool.

Both programs use lower bounds for the lengths `G(r)` of optimal rulers with `r < J` marks.
These bounds follow by induction from `G(1) = 0` and `G(2) = 1`. The enumeration for `J` marks
reads only entries with `r < J`. The answer `NONE` for the cell `(1,J,G(J))` shows that no
ruler with `J` marks is shorter than the entry for `J`. We check these cells for `J = 3, …, 15`
in increasing order. Both programs report `NONE` on the 63 original exclusions and `FOUND` on 9 controls.
`data/exclusions.txt` records the ruler and node counts for the exclusions.

### Separate exclusion at N = 131

The cell `(9,13,131)` was excluded by `search_matrix.c` and by a separately written program, `dgr5.cpp`.
The latter derives the shorter ruler lengths, chooses its own weights and updates the budget at each node.
Both enumerate 5,966,304 rulers and report `NONE`. The node counts differ because the searches use different pruning rules.
The two records in `records/` supersede the exclusion at `N = 130` for this bound.
The C++ code uses `float` and `double` for weight selection and `double` for timing.
After rounding, all exclusion decisions use integers. The matrix search reads symmetric integer weights from `records/w131.txt`.

The C++ weight routine also supplied the matrix weights.
The lower bound 132 rests on these two searches, and the Lean theorem `has_9_13_135` gives the upper bound 135.

For a separate replay from the package root on a system with GNU C11, C++20 and POSIX threads, use

```sh
gcc -O3 -march=native -std=gnu11 -DMASK_WORDS=3 -o ../search_matrix search/search_matrix.c -lpthread
../search_matrix records/w131.txt 10 13 9 131
g++ -O3 -march=native -std=c++20 -static -o ../dgr5 search/dgr5.cpp
../dgr5 9 mirror 9 13 131
```

The commands above repeat the two searches at `N = 131`.
The commands place both executables in the parent directory to keep the package file list unchanged.
The archived C++ run used g++ 16.2.0. Its source retains the historical name `dgr3` in a comment.
A replay may choose different integer weights. Compare the ruler count and verdict.

## Relation to other work

Kløve introduced `H(I,J)`. Shearer and Xiu, Fan and Liang extended the table.
Xu, Xiu, Fan and Liang
(arXiv:2409.14409) gave further constructions. Shmalo determined `H(9,12) ≥ 109`. Shao, Abdollahzadeh
Ahangar and Rao (Zenodo 25508474) published partitions of length 99, 120 and 156 and exhaustive counts
that give the six values credited to them above. Recent Lean formalizations of the disjoint Golomb ruler
problem (Zenodo 25664123 and several GitHub repositories) concern conjectures of Xiu, Fan and Liang,
not the cells determined here.

Sidon–Ramsey numbers concern partitions of the entire interval into Sidon sets of unrestricted sizes.
Zachary Frazier (Zenodo 25674826) reports `SR(9) = 103`, `SR(10) = 122` and `SR(11) = 146`.
The upper bound for `SR(9)` has a certificate accepted by an independent checker, and those for `SR(10)` and `SR(11)` come from exhaustive searches.
These results do not determine the fixed-size packings studied here.

## How to verify

For an offline package check with Python alone, use `python3 verify.py --records-only`.
Add `--force-fail` for the corresponding fault tests. This mode checks hashes, source structure,
the public lists, families, partitions, bounds, weights and records (84,980 integer checks).
It skips all searches, Lean builds and kernel replays.

Requirements: [elan](https://github.com/leanprover/elan) (it installs Lean 4.37.1 from
`lean-toolchain`), Python 3.8 or later, a C11 compiler with POSIX threads for the search, and at
least 16 GB of free memory (for `leanchecker` and `nanoda`). No Mathlib and no network access.

```
python3 verify.py                    # Lean, integer checks, search cells with J <= 12 (time varies)
python3 verify.py --search           # the same with every cell of data/weights.txt (several hours)
python3 search/run_search.py --all   # only the search, both C programs on data/weights.txt
python3 verify.py --force-fail       # plants faults one at a time; must end with EXIT=1
```

With `--all`, `search/run_search.py` runs both C programs on every cell of `data/weights.txt`, compares the
exclusions with the records and checks the control families. The default run covers `J ≤ 12`
except for `(9,12,112)` in both programs and `(8,11,92)` in `search_lists.c`.

`verify.py` checks the file list and `SHA256SUMS.txt`, builds the library serially from scratch, runs
`#print axioms` on every declaration (1,791 in all, none depends on an axiom), traces every
declaration directly, compares the printed statements with `STATEMENTS.txt`, exports the library and
checks it with `leanchecker` and `nanoda` (`permitted_axioms []`, 2,719 declarations) when they
are installed, runs the independent integer checker `check/integer_check.py` (85,118 checks,
`FloatOps=0`), and compiles and runs the two C programs. It prints `EXIT=0` on success.
`leanchecker` ships with Lean; `nanoda` is at https://github.com/ammkrn/nanoda_lib (set
`NANODA=/path/to/nanoda_bin`).

## Files

| Path | Content |
|---|---|
| `src/DisjointGolomb/` | Lean sources (52 modules, core only) |
| `STATEMENTS.txt` | printed statements of the 47 theorems and the definitions they use |
| `search/` | the two C programs, the separate C++ source, `common.h`, and `run_search.py` (compile, run, compare) |
| `records/` | `pk131.log`, `M913_N131.log`, `w131.txt` and a Korean guide |
| `data/weights.txt` | the cells and their point weights (input of the C programs) |
| `data/exclusions.txt` | results of both C programs for the 63 original exclusions: ruler counts and search nodes |
| `data/families.json`, `data/values.json` | the families of the Lean sources, the table of values |
| `check/integer_check.py` | independent integer checker (Python integers only) |
| `tools/` | Lean scripts used by `verify.py` (axiom scan, statements) |
| `MANUSCRIPT.md`, `MANUSCRIPT.tex` | the manuscript |
| `MANUSCRIPT.pdf` | the manuscript compiled from `MANUSCRIPT.tex` (pdfLaTeX) |
| `SUMMARY_KO.md` | summary in Korean |
| `verify.py`, `SHA256SUMS.txt` | verification script, checksums |

## References

- W. C. Babcock, Intermodulation interference in radio systems, Bell System Technical Journal 32 (1953)
  63–73.
- G. S. Bloom, S. W. Golomb, Applications of numbered undirected graphs, Proc. IEEE 65 (1977) 562–570.
- S. Sidon, Ein Satz über trigonometrische Polynome und seine Anwendung in der Theorie der
  Fourier-Reihen, Math. Ann. 106 (1932) 536–539.
- P. Erdős, P. Turán, On a problem of Sidon in additive number theory, and on some related problems,
  J. London Math. Soc. 16 (1941) 212–215.
- Z. Frazier, The Sidon–Ramsey numbers SR(9), SR(10) and SR(11) (2026).
  [Certificates and run logs](https://doi.org/10.5281/zenodo.25674826).
  [Code and verification details](https://github.com/zfrzr/certified-combinatorics/tree/main/projects/sidon-ramsey).
- T. Kløve, Bounds and constructions of disjoint sets of distinct difference sets, IEEE Trans. Inform.
  Theory 36 (1990) 184–190. doi:10.1109/18.50389.
- J. B. Shearer, Some new disjoint Golomb rulers, IEEE Trans. Inform. Theory 44 (1998) 3151–3153. doi:10.1109/18.737546.
  [Table 1 on Shearer’s page](https://web.archive.org/web/20170622114145/http://www.research.ibm.com:80/people/s/shearer/dgr.html).
- W. Chen, A mathematical problem in the distribution of frequencies for mobile radio systems, Journal of Systems Science and Mathematical Sciences 2 (1982), no. 1, 28–35.
- W. Chen, Z. Chen, T. Kløve, New constructions of disjoint distinct difference sets, Des. Codes
  Cryptogr. 15 (1998) 157–165.
- B. Xiu, C. Fan, M. Liang, On disjoint Golomb rulers, arXiv:1405.4535 (2014).
- X. Xu, B. Xiu, C. Fan, M. Liang, Some constructive results on disjoint Golomb rulers,
  arXiv:2409.14409 (2024).
- Y. Shmalo, Nine Sidon sets do not partition {1,...,108}, Zenodo, doi:10.5281/zenodo.25183403 (2026).
- Z. Shao, H. Abdollahzadeh Ahangar, Y. Rao, Data and code for The regularity threshold for disjoint
  Golomb rulers, Zenodo, doi:10.5281/zenodo.25508474 (2026).
- A. Voskresenskii, Refutation of the arbitrary-host disjoint Golomb rulers conjecture via H(2, 9) = 46,
  Zenodo, doi:10.5281/zenodo.25664123 (2026).
