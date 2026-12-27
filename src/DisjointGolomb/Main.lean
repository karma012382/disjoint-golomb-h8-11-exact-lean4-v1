import DisjointGolomb.Exact.Columns
import DisjointGolomb.Bounds.LargeCells
import DisjointGolomb.Bounds.SmallCells
import DisjointGolomb.Partitions.Marks9
import DisjointGolomb.Partitions.Marks10
import DisjointGolomb.Partitions.Marks11
import DisjointGolomb.Partitions.Marks12
import DisjointGolomb.Partitions.Marks13

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-! # Main theorems

**Theorems with no hypothesis about a computation.**

* `family_8_11_93` : `{1,…,93}` contains 8 disjoint Golomb rulers with 11 marks, that is, `H(8,11) ≤ 93`;
* `column_1`, …, `column_8` : `H(I, J)` for `J ≤ 8` and every `I ≥ 1`, lower bounds included;
* `H_9_tail`, …, `H_13_tail` : `H(I, J) = I·J` for `J = 9, 10, 11, 12, 13` and `I ≥ 7, 8, 9, 10, 12`;
* `has_I_J_N` : the explicit families behind all upper bounds, including `has_9_13_135` and
  `has_11_13_148`. The latter is the family printed in Xiu, Fan and Liang, Table IV.

**Theorems with an exclusion hypothesis.**  `H_8_11_eq_93` and the theorems whose names end in `_of_excluded` take
`¬ HasDGR I J (N-1)` as an argument.  These exclusions are results of the exhaustive integer search in the
directory `search/`; they are finite computations outside Lean. -/

namespace DisjointGolomb

/-- `{1,…,93}` contains 8 pairwise disjoint Golomb rulers with 11 marks each. -/
theorem family_8_11_93 : HasDGR 8 11 93 := has_8_11_93

/-- `H(8,11) = 93`, given that `{1,…,92}` does not contain such a family. -/
theorem H_8_11_eq_93 (excluded : ¬ HasDGR 8 11 92) : IsH 8 11 93 := H_8_11_of_excluded excluded

/-- For any value `N` of `H(8,11)`, `N ≤ 93`. -/
theorem H_8_11_le_93 {N : Nat} (h : IsH 8 11 N) : N ≤ 93 :=
  match Nat.lt_or_ge 93 N with
  | .inl lt => absurd family_8_11_93 (h.2.2 93 (Nat.le_of_ble_eq_true rfl) lt)
  | .inr le => le

end DisjointGolomb
