import DisjointGolomb.Exact.SingleRuler
import DisjointGolomb.Search.Tables

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  `J = 5`: exclusions and exact values for small `I`.  There are 88 rulers with first mark 1 inside `[1,15]`.
-/

namespace DisjointGolomb

noncomputable def lits_5 : List (List Nat) := [
  [15,14,11,9,1], [15,13,10,9,1], [14,13,10,8,1], [14,12,9,8,1],
  [15,14,12,7,1], [14,12,11,7,1], [15,14,10,7,1], [14,10,9,7,1],
  [15,14,12,6,1], [15,13,12,6,1], [13,12,10,6,1], [15,13,9,6,1],
  [15,14,12,5,1], [15,13,12,5,1], [14,13,11,5,1], [14,12,11,5,1],
  [13,12,10,5,1], [13,11,10,5,1], [14,13,8,5,1], [15,14,7,5,1],
  [15,12,7,5,1], [15,13,6,5,1], [15,12,6,5,1], [14,12,6,5,1],
  [14,8,6,5,1], [15,14,10,4,1], [15,11,10,4,1], [15,13,9,4,1],
  [15,11,9,4,1], [14,13,8,4,1], [15,14,6,4,1], [14,13,6,4,1],
  [13,12,6,4,1], [15,13,5,4,1], [14,12,5,4,1], [13,11,5,4,1],
  [12,10,5,4,1], [15,14,11,3,1], [15,12,11,3,1], [15,14,10,3,1],
  [14,13,10,3,1], [15,11,10,3,1], [14,11,10,3,1], [14,13,9,3,1],
  [13,12,9,3,1], [14,10,9,3,1], [13,10,9,3,1], [12,11,8,3,1],
  [12,9,8,3,1], [15,14,7,3,1], [15,12,7,3,1], [15,10,7,3,1],
  [15,14,6,3,1], [14,13,6,3,1], [13,12,6,3,1], [15,7,6,3,1],
  [14,7,6,3,1], [15,11,4,3,1], [15,10,4,3,1], [14,10,4,3,1],
  [13,9,4,3,1], [14,8,4,3,1], [15,13,10,2,1], [15,12,10,2,1],
  [15,13,9,2,1], [14,12,9,2,1], [15,11,9,2,1], [14,11,9,2,1],
  [13,11,8,2,1], [13,10,8,2,1], [14,11,7,2,1], [14,10,7,2,1],
  [15,13,6,2,1], [15,12,6,2,1], [14,12,6,2,1], [15,9,6,2,1],
  [15,13,5,2,1], [14,12,5,2,1], [13,11,5,2,1], [12,10,5,2,1],
  [15,7,5,2,1], [14,7,5,2,1], [15,11,4,2,1], [15,10,4,2,1],
  [14,10,4,2,1], [15,9,4,2,1], [13,9,4,2,1], [13,8,4,2,1]]

theorem cov_5 : Cov [6,3,1,0] 15 lits_5 := cov_of gok5 (by decide +kernel)

/-- `[1,12]` does not contain 2 disjoint Golomb rulers with 5 marks. -/
theorem no_2_5_12 : ¬ HasDGR 2 5 12 :=
  none_of cov_5 0 2 2 12 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- `[1,15]` does not contain 3 disjoint Golomb rulers with 5 marks. -/
theorem no_3_5_15 : ¬ HasDGR 3 5 15 :=
  none_of cov_5 56065385621066287980927568857132961834527197068416116870832428800941288464135639572376282202112 7 3 15 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- An explicit family. -/
theorem has_1_5 : HasDGR 1 5 12 := chk_has [
  [1,2,5,10,12]] (by decide +kernel)

/-- An explicit family. -/
theorem has_2_5 : HasDGR 2 5 13 := chk_has [
  [1,3,8,9,12],
  [2,5,6,11,13]] (by decide +kernel)

/-- An explicit family. -/
theorem has_3_5 : HasDGR 3 5 16 := chk_has [
  [1,3,8,9,12],
  [2,6,7,13,15],
  [4,5,11,14,16]] (by decide +kernel)

/-- `H(1, 5) = 12` -/
theorem H_1_5 : IsH 1 5 12 := IsH.of_gap has_1_5 no5
/-- `H(2, 5) = 13` -/
theorem H_2_5 : IsH 2 5 13 := IsH.of_gap has_2_5 no_2_5_12
/-- `H(3, 5) = 16` -/
theorem H_3_5 : IsH 3 5 16 := IsH.of_gap has_3_5 no_3_5_15

end DisjointGolomb
