# Disjoint Golomb rulers: H(8,11) = 93 and neighbouring exact values

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · Version 1.1 · 2026-12-28

## Abstract

`H(I,J)` is the least `N` such that `{1,…,N}` contains `I` pairwise disjoint Golomb rulers with `J`
marks. Table II of Xiu, Fan and Liang (arXiv:1405.4535) gives only upper bounds for the cells
`(8,11)`, `(8,12)`, `(9,12)`, `(8,13)`, `(9,13)`, `(10,13)`, and Shmalo (doi:10.5281/zenodo.25183403)
lists the determination of `H(9,12)`, known to lie between 109 and 115, as an open problem. We prove
`H(8,11) = 93`, `H(8,12) = 108`, `H(9,12) = 113`, `H(8,13) = 128`, the values `H(I,14)` for
`5 ≤ I ≤ 9` and `H(I,15)` for `2 ≤ I ≤ 7`, and `132 ≤ H(9,13) ≤ 135`, `135 ≤ H(10,13) ≤ 138`. Every
upper bound is an explicit family checked in Lean 4 (v4.37.1, without Mathlib and without axioms,
1,791 declarations). The values for `J ≤ 8`, known from Kløve and Shearer, and the regular tails
`H(I,J) = I·J` for `J = 9, …, 13` are proved in Lean without hypotheses.
The lower bounds above `I·J` for `J ≥ 9` use exhaustive search. The 63 original exclusions use two C programs.
For `(9,13,131)` the programs are `search_matrix.c` and `dgr5.cpp`. Where used in Lean, these exclusions are explicit hypotheses.

## 1. Introduction

A Golomb ruler with `J` marks is a set of `J` integers whose positive differences are distinct. Such
rulers go back to Babcock [Bab] and Bloom and Golomb [BG]; as sets they are the finite Sidon sets of
[Si, ET]. According to Xiu, Fan and Liang [XFL], Chen [Ch] first considered disjoint families
for the allocation of radio frequencies. Kløve [Kl] defined `H(I,J)` as the least `N` such that
`{1,…,N}` contains `I` pairwise disjoint Golomb rulers with `J` marks and gave a table.
Shearer [She] determined the values for `J ≤ 9` and, for `10 ≤ J ≤ 13`, for `I ≤ 6`.
Chen, Chen and Kløve [CCK] gave further constructions.
The regularity threshold `τ(J)` is the least `I₀` with `H(I,J) = I·J` for all `I ≥ I₀`.
Xiu, Fan and Liang [XFL] extended the table to `7 ≤ I ≤ 13`, `10 ≤ J ≤ 13`. Their Table II gives `H(8,11) ≤ 94`, `H(8,12) ≤ 109`, `H(9,12) ≤ 115`,
`H(8,13) ≤ 130`, `H(9,13) ≤ 135`, `H(10,13) ≤ 141` and `H(11,13) ≤ 148`, none of them marked as exact.
Shmalo [Sh] proved `H(9,12) ≥ 109` and asked to "Determine H(9, 12), which by Corollary 2 lies between
109 and 115" (open problem 3). Shao, Abdollahzadeh Ahangar and Rao [SAR] published filling families of
length 99, 120 and 156, so `H(9,11) = 99`, `H(10,12) = 120` and `H(12,13) = 156`, and exhaustive counts
that give `H(2,14) = 130`, `H(3,14) = 132` and `H(4,14) = 133`.

**Theorem 1.** `H(8,11) = 93`, `H(8,12) = 108`, `H(9,12) = 113`, `H(8,13) = 128`;
`H(5,14), …, H(9,14) = 136, 141, 144, 148, 152`; `H(2,15), …, H(7,15) = 153, 157, 159, 163, 165, 169`;
`132 ≤ H(9,13) ≤ 135`, `135 ≤ H(10,13) ≤ 138`, `H(10,14) ≥ 153` and `H(8,15) ≥ 171`.

The upper bound 135 for `H(9,13)` is stated in [XFL, Table II], but the family printed
for it in their Table IV has largest mark 136. An explicit family in `{1,…,135}` is given here.
The family for `H(11,13) ≤ 148` is the one printed in [XFL, Table IV].

Together with the regular tails these results give `τ(9), …, τ(12) = 7, 8, 9, 10`.
The first two are due to Shearer [She] and to Xiu, Fan and Liang [XFL], respectively.
The other two also follow from the families of Shao, Abdollahzadeh Ahangar and Rao [SAR]
and the lower bounds of Xiu, Fan and Liang [XFL] and Shmalo [Sh].
For `J = 13`, the inequality `H(10,13) > 130` rules out the previously possible threshold 10.
The tail from `I = 12` leaves `τ(13) ∈ {11, 12}`.

## 2. Definitions

Throughout, `I, J ≥ 1`. In Lean (`Definitions.lean`) a ruler is a list of natural numbers.

- `Sidon r`: for marks `a, b, c, d` of `r`, `a + b = c + d` implies `{a, b} = {c, d}`.
- `IsDGR I J N R`: `R` has `I` members, each a list of `J` distinct marks in `{1,…,N}` with `Sidon`, and
  the members are pairwise disjoint. `HasDGR I J N`: some `R` has `IsDGR I J N R`.
- `IsH I J N`: `0 < N`, `HasDGR I J N`, and `¬ HasDGR I J M` for all `0 < M < N`.

`Sidon` is the usual condition that all positive differences are distinct; `IsH I J N` says
`H(I,J) = N`.

## 3. Results

The values for `9 ≤ J ≤ 15`:

| J | I=1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | further |
|---|---|---|---|---|---|---|---|---|---|---|
| 9 | 45 | 46 | 49 | 52 | 54 | 58 | 63 | 72 | 81 | `9I` for `I ≥ 7` |
| 10 | 56 | 59 | 61 | 64 | 67 | 70 | 74 | 80 | 90 | `10I` for `I ≥ 8` |
| 11 | 73 | 75 | 77 | 80 | 82 | 85 | 88 | **93** | 99 | `11I` for `I ≥ 9` |
| 12 | 86 | 89 | 92 | 96 | 98 | 101 | 105 | **108** | **113** | `12I` for `I ≥ 10` |
| 13 | 107 | 108 | 113 | 115 | 118 | 121 | 124 | **128** | 132..135 | `I = 10`: 135..138; `I = 11`: 143..148; `13I` for `I ≥ 12` |
| 14 | 128 | 130 | 132 | 133 | **136** | **141** | **144** | **148** | **152** | `I = 10`: at least 153 |
| 15 | 152 | **153** | **157** | **159** | **163** | **165** | **169** | at least 171 | | |

The 15 bold entries are the new exact values. The values for `J ≤ 9` and for
`10 ≤ J ≤ 13` with `I ≤ 6` are those of Kløve and Shearer [Kl] [She] (see Table 1 on
Shearer's page). Those for `I = 7`, `10 ≤ J ≤ 13` appear in [XFL, Table II].
We recompute them all. For `I = 1` we have `H(1,J) = G(J) + 1`, where `G(J)` is the
length of an optimal Golomb ruler (OEIS A003022).

For `J ≤ 8` (Lean theorems `column_1` … `column_8`): `H(I,1) = I`, `H(I,2) = 2I`, `H(1,3) = 4`,
`H(1,4) = 7`, `H(2,4) = 9`, `H(1..3,5) = 12, 13, 16`, `H(1..3,6) = 18, 19, 21`,
`H(1..4,7) = 26, 27, 30, 32`, `H(1..5,8) = 35, 37, 38, 41, 44`, and `H(I,J) = I·J` for all other `I`.

**Scope of the Lean proofs**

- without hypotheses: `family_8_11_93` (`HasDGR 8 11 93`), `H_8_11_le_93`, `column_1` … `column_8`,
  `H_9_tail` … `H_13_tail` (`H(I,J) = I·J` for `J = 9, …, 13` and `I ≥ 7, 8, 9, 10, 12`),
  `has_9_13_135`, `has_10_13_138`, `has_11_13_148`, and the explicit families behind every upper bound;
- with exclusion hypotheses `¬ HasDGR I J (N−1)`: `H_8_11_eq_93`, `column_9_of_excluded` …
  `column_12_of_excluded` (6, 7, 8, 9 hypotheses), `H_I_13_of_excluded` (`I ≤ 8`),
  `H_I_14_of_excluded` (`I ≤ 9`) and `H_I_15_of_excluded` (`I ≤ 7`).

The 47 selected statements, with the 11 definitions they use, are in `STATEMENTS.txt`. The bounds
`H(9,13) ≥ 132`, `H(10,13) ≥ 135` and `H(8,15) ≥ 171` are the exclusions at 131, 134 and 170;
`H(10,14) ≥ 153` follows from `H(9,14) = 152` and `H(I+1,J) ≥ H(I,J) + 1`.
Indeed, `N = H(I+1,J)` lies in at most one member of a family attaining `N`.
Removing that member, or any member if there is none, leaves `I` rulers in `{1,…,N−1}`.
The bound `H(11,13) ≥ 143` follows by counting marks. These five lower bounds
are not stated as separate Lean theorems.

## 4. Upper bounds and regular tails

Every upper bound is an explicit family. A Boolean test (marks in range, `Sidon` by comparing all sums,
disjointness) is evaluated by the Lean kernel (`decide +kernel`), and `WitnessChecker.lean` proves it
sound. The family for `H(8,11) ≤ 93` is

    1 16 18 28 34 39 47 48 84 87 91 | 2 10 19 42 52 55 66 67 71 73 93 | 3 23 27 29 30 41 60 70 75 83 92
    4 12 22 26 31 33 56 57 69 72 89 | 5 7 24 25 32 36 58 64 74 79 88 | 6 9 14 20 40 44 53 63 65 80 81
    8 13 21 43 50 59 61 62 76 82 86 | 11 15 17 35 38 49 68 77 78 85 90

and leaves 37, 45, 46, 51, 54 unused.

Since the `I·J` marks of a family are distinct, `H(I,J) ≥ I·J`. A family of `I₀` rulers that fills
`{1,…,I₀·J}` and one of `I₁` rulers that fills `{1,…,I₁·J}` give, after shifting the second by `I₀·J`, a
family of `I₀ + I₁` rulers that fills `{1,…,(I₀+I₁)·J}`. Seed families for `I₀ ≤ I < 2I₀`
(`Partitions/`) therefore give `H(I,J) = I·J` for all `I ≥ I₀`.

## 5. Lower bounds

**Weighted search.** To exclude `I` disjoint rulers with `J` marks in `{1,…,N}`, let `N ≥ I·J` and give
each point a non-negative integer weight. Otherwise counting suffices. A family uses `I·J` points.
Let `D` be the total weight minus the sum of the `N − I·J` smallest weights.
The weight of a family is at most `D`. List the rulers by weight, with ties in a fixed order.
Choose the members in this order. When `k` members are missing and the remaining budget is `d`,
the next member weighs at most `d/k`, since all `k` missing members weigh at least as much.
This search is exhaustive for all non-negative integer weights, so the weights affect only the
running time. The mirror reduction in `search_matrix.c` also needs symmetric weights,
`w(x) = w(N + 1 − x)`, which the program checks.

**In Lean (`J ≤ 8`).** `Search/Enumeration.lean` enumerates all Golomb rulers with `J` marks in `{1,…,N}` and proves
the enumeration complete. `Search/WeightOrder.lean` proves the search sound with the total weight
as budget, which is at least `D`. The kernel evaluates the search for every cell needed by
`column_3` through `column_8`.

**By two C programs (`J ≥ 9`).** `search/search_matrix.c` lists the rulers by cost `w(R) − b`, where `b` is the smallest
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
in increasing order. For each of the 63 original excluded cells (50 with `I ≥ 2`, 13
single-ruler cells) both programs answer `NONE`, and the numbers of rulers and of search nodes are
recorded in `data/exclusions.txt`; for 9 control cells at a known value both find a family. The cell
`(8,11,92)` has 2,328,072 rulers.

**The additional exclusion.** The cell `(9,13,131)` was excluded by `search_matrix.c` and by a separately written program, `dgr5.cpp`.
The latter derives the shorter ruler lengths, chooses its own weights and updates the budget at each node.
Both enumerate 5,966,304 rulers and report `NONE`. The node counts differ because the searches use different pruning rules.
The two records in `records/` supersede the exclusion at `N = 130` for this bound.
The C++ code uses `float` and `double` for weight selection and `double` for timing.
After rounding, all exclusion decisions use integers. The matrix search reads symmetric integer weights from `records/w131.txt`.

## 6. Formal verification

The 52 modules use only the Lean 4.37.1 core library. The serial build sets
`autoImplicit=false` and `warningAsError=true`. `verify.py` runs `#print axioms` on all 1,791
declarations and traces every declaration directly (825 theorems, 0 axioms; compiler
auxiliaries are counted separately). The export is accepted by `leanchecker` and by `nanoda` with
`permitted_axioms []` (2,719 declarations). The statements of the 47 theorems and the
11 definitions they depend on are printed by Lean and compared with `STATEMENTS.txt`.
`verify.py --force-fail` plants faults one at a time (among them a weakened statement, a `sorry`, an
axiom, a changed literal in the export, a planted error in each row of the integer checker and three
planted faults in the search) and checks that each one is rejected.

## 7. Independent integer checks

`check/integer_check.py` uses Python integers only and shares no code with the Lean development or the
C programs. It checks every family of `data/families.json` against the definition and against the Lean
sources, the seed families of the regular tails, the table `data/values.json` (monotonicity, `I·J`, a
family for each value and finite upper bound), the exclusion hypotheses and the two sets of records.
It checks weight symmetry, solves small cells without weights and recounts selected rulers.
The full suite performs 85,118 checks with `BAD=0`. The `--records-only` option performs 84,980 of them without a search.
With `--all`, `search/run_search.py` runs both C programs on every cell in `data/weights.txt`, compares the
exclusions with the records and checks the control families. The default run covers `J ≤ 12`
except for `(9,12,112)` in both programs and `(8,11,92)` in `search_lists.c`.

## 8. Related work

Kløve [Kl] introduced `H(I,J)`. Shearer [She] and Xiu, Fan and Liang [XFL] extended the table.
Xu, Xiu, Fan and Liang [XXFL] gave further
constructions. Shmalo [Sh] proved `H(9,12) ≥ 109`. Shao, Abdollahzadeh Ahangar and Rao [SAR] published the
data behind the six values credited to them in Section 1. Voskresenskii [Vo] and several GitHub
repositories formalize in Lean the value `H(2,9) = 46` and refutations of conjectures of [XFL]; they do
not concern the cells of Theorem 1.

Sidon–Ramsey numbers concern partitions of the entire interval into Sidon sets of unrestricted sizes.
Zachary Frazier [Fr] reports `SR(9) = 103`, `SR(10) = 122` and `SR(11) = 146`.
The upper bound for `SR(9)` has a certificate accepted by an independent checker, and those for `SR(10)` and `SR(11)` come from exhaustive searches.
These results do not determine the fixed-size packings studied here.

## AI-assisted research disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## References

- [Bab] W. C. Babcock, Intermodulation interference in radio systems, Bell System Technical Journal 32
  (1953) 63–73.
- [BG] G. S. Bloom, S. W. Golomb, Applications of numbered undirected graphs, Proc. IEEE 65 (1977)
  562–570.
- [Ch] W. Chen, A mathematical problem in the distribution of frequencies for mobile radio systems, Journal of Systems Science and Mathematical Sciences 2 (1982), no. 1, 28–35.
- [CCK] W. Chen, Z. Chen, T. Kløve, New constructions of disjoint distinct difference sets, Des. Codes
  Cryptogr. 15 (1998) 157–165.
- [ET] P. Erdős, P. Turán, On a problem of Sidon in additive number theory, and on some related problems,
  J. London Math. Soc. 16 (1941) 212–215.
- [Fr] Z. Frazier, The Sidon–Ramsey numbers SR(9), SR(10) and SR(11) (2026).
  [Certificates and run logs](https://doi.org/10.5281/zenodo.25674826).
  [Code and verification details](https://github.com/zfrzr/certified-combinatorics/tree/main/projects/sidon-ramsey).
- [Kl] T. Kløve, Bounds and constructions of disjoint sets of distinct difference sets, IEEE Trans.
  Inform. Theory 36 (1990) 184–190. doi:10.1109/18.50389.
- [SAR] Z. Shao, H. Abdollahzadeh Ahangar, Y. Rao, Data and code for The regularity threshold for
  disjoint Golomb rulers, Zenodo, doi:10.5281/zenodo.25508474 (2026).
- [Sh] Y. Shmalo, Nine Sidon sets do not partition {1,...,108}, Zenodo, doi:10.5281/zenodo.25183403
  (2026).
- [She] J. B. Shearer, Some new disjoint Golomb rulers, IEEE Trans. Inform. Theory 44 (1998) 3151–3153. doi:10.1109/18.737546.
  [Table 1 on Shearer’s page](https://web.archive.org/web/20170622114145/http://www.research.ibm.com:80/people/s/shearer/dgr.html).
- [Si] S. Sidon, Ein Satz über trigonometrische Polynome und seine Anwendung in der Theorie der
  Fourier-Reihen, Math. Ann. 106 (1932) 536–539.
- [Vo] A. Voskresenskii, Refutation of the arbitrary-host disjoint Golomb rulers conjecture via
  H(2, 9) = 46, Zenodo, doi:10.5281/zenodo.25664123 (2026).
- [XFL] B. Xiu, C. Fan, M. Liang, On disjoint Golomb rulers, arXiv:1405.4535 (2014).
- [XXFL] X. Xu, B. Xiu, C. Fan, M. Liang, Some constructive results on disjoint Golomb rulers,
  arXiv:2409.14409 (2024).
