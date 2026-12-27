set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  # Disjoint Golomb rulers and the function `H(I, J)`

  `H(I, J)` is the smallest `N` such that `{1,…,N}` contains `I` pairwise disjoint Golomb rulers with `J` marks
  each (arXiv:1405.4535).  Rulers are lists of natural numbers.  For positive `I` and `J` the definitions express
  the same conditions as `IsDGRFamily` and `IsLeastDGRScope` in the Formal Conjectures library.
-/

namespace DisjointGolomb

/-- A Sidon set: equal sums come from the same pair. -/
def Sidon (r : List Nat) : Prop :=
  ∀ a, a ∈ r → ∀ b, b ∈ r → ∀ c, c ∈ r → ∀ d, d ∈ r →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- A list without repeated entries. -/
def Distinct : List Nat → Prop
  | [] => True
  | x :: r => ¬ (x ∈ r) ∧ Distinct r

/-- Two lists have no common entry. -/
def Disj (r s : List Nat) : Prop := ∀ x, x ∈ r → ¬ (x ∈ s)

/-- Rulers at different positions of the list are disjoint. -/
def PairDisj : List (List Nat) → Prop
  | [] => True
  | r :: R => (∀ s, s ∈ R → Disj r s) ∧ PairDisj R

/-- `R` consists of `I` pairwise disjoint Golomb rulers with `J` marks in `{1,…,N}`. -/
structure IsDGR (I J N : Nat) (R : List (List Nat)) : Prop where
  count : R.length = I
  size : ∀ r, r ∈ R → r.length = J
  nodup : ∀ r, r ∈ R → Distinct r
  lower : ∀ r, r ∈ R → ∀ x, x ∈ r → 1 ≤ x
  upper : ∀ r, r ∈ R → ∀ x, x ∈ r → x ≤ N
  sidon : ∀ r, r ∈ R → Sidon r
  disj : PairDisj R

/-- `{1,…,N}` contains `I` pairwise disjoint Golomb rulers with `J` marks. -/
def HasDGR (I J N : Nat) : Prop := ∃ R, IsDGR I J N R

/-- `H(I, J) = N` : there is a family in `{1,…,N}`, and none in `{1,…,M}` for `0 < M < N`. -/
def IsH (I J N : Nat) : Prop :=
  0 < N ∧ HasDGR I J N ∧ ∀ M, 0 < M → M < N → ¬ HasDGR I J M

end DisjointGolomb
