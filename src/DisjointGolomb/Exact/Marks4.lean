import DisjointGolomb.Exact.SingleRuler
import DisjointGolomb.Search.Tables

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  `J = 4`: exclusions and exact values for small `I`.  There are 8 rulers with first mark 1 inside `[1,8]`.
-/

namespace DisjointGolomb

noncomputable def lits_4 : List (List Nat) := [
  [8,7,5,1], [8,6,5,1], [8,7,3,1], [7,6,3,1],
  [8,4,3,1], [8,6,2,1], [7,5,2,1], [8,4,2,1]]

theorem cov_4 : Cov [3,1,0] 8 lits_4 := cov_of gok4 (by decide +kernel)

/-- `[1,8]` does not contain 2 disjoint Golomb rulers with 4 marks. -/
theorem no_2_4_8 : ¬ HasDGR 2 4 8 :=
  none_of cov_4 0 3 2 8 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- An explicit family. -/
theorem has_1_4 : HasDGR 1 4 7 := chk_has [
  [1,2,5,7]] (by decide +kernel)

/-- An explicit family. -/
theorem has_2_4 : HasDGR 2 4 9 := chk_has [
  [1,3,4,8],
  [2,6,7,9]] (by decide +kernel)

/-- `H(1, 4) = 7` -/
theorem H_1_4 : IsH 1 4 7 := IsH.of_gap has_1_4 no4
/-- `H(2, 4) = 9` -/
theorem H_2_4 : IsH 2 4 9 := IsH.of_gap has_2_4 no_2_4_8

end DisjointGolomb
