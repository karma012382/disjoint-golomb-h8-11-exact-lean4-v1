import DisjointGolomb.Exact.SingleRuler
import DisjointGolomb.Search.Tables

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  `J = 6`: exclusions and exact values for small `I`.  There are 56 rulers with first mark 1 inside `[1,20]`.
-/

namespace DisjointGolomb

noncomputable def lits_6 : List (List Nat) := [
  [20,18,17,12,8,1], [19,18,16,11,7,1], [20,19,16,9,7,1], [20,18,17,10,6,1],
  [20,19,16,8,6,1], [20,17,16,8,6,1], [18,17,14,8,6,1], [20,18,10,7,6,1],
  [20,16,9,7,6,1], [20,18,17,12,5,1], [20,15,14,12,5,1], [19,18,16,11,5,1],
  [20,18,17,10,5,1], [18,17,10,7,5,1], [20,19,15,13,4,1], [20,18,14,13,4,1],
  [19,18,14,12,4,1], [19,17,13,12,4,1], [20,19,13,9,4,1], [20,18,9,8,4,1],
  [18,17,10,6,4,1], [20,18,13,5,4,1], [20,15,13,5,4,1], [20,18,10,5,4,1],
  [20,19,15,12,3,1], [20,17,13,12,3,1], [20,17,16,11,3,1], [20,15,14,11,3,1],
  [20,19,16,9,3,1], [20,19,16,8,3,1], [20,17,16,8,3,1], [18,17,14,8,3,1],
  [20,19,12,7,3,1], [20,17,8,7,3,1], [19,16,8,7,3,1], [20,19,12,6,3,1],
  [20,16,11,4,3,1], [20,15,11,4,3,1], [20,16,9,4,3,1], [20,13,9,4,3,1],
  [20,18,15,9,2,1], [20,18,14,9,2,1], [18,15,13,9,2,1], [18,14,12,9,2,1],
  [20,17,12,8,2,1], [20,18,9,6,2,1], [20,17,8,6,2,1], [19,16,8,6,2,1],
  [20,18,13,5,2,1], [20,15,13,5,2,1], [20,18,12,5,2,1], [20,14,12,5,2,1],
  [18,16,11,5,2,1], [18,13,11,5,2,1], [19,15,9,4,2,1], [19,13,9,4,2,1]]

theorem cov_6 : Cov [11,6,3,1,0] 20 lits_6 := cov_of gok6 (by decide +kernel)

/-- `[1,18]` does not contain 2 disjoint Golomb rulers with 6 marks. -/
theorem no_2_6_18 : ¬ HasDGR 2 6 18 :=
  none_of cov_6 0 3 2 18 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- `[1,20]` does not contain 3 disjoint Golomb rulers with 6 marks. -/
theorem no_3_6_20 : ¬ HasDGR 3 6 20 :=
  none_of cov_6 0 6 3 20 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- An explicit family. -/
theorem has_1_6 : HasDGR 1 6 18 := chk_has [
  [1,2,5,11,13,18]] (by decide +kernel)

/-- An explicit family. -/
theorem has_2_6 : HasDGR 2 6 19 := chk_has [
  [1,6,8,14,17,18],
  [2,3,10,13,15,19]] (by decide +kernel)

/-- An explicit family. -/
theorem has_3_6 : HasDGR 3 6 21 := chk_has [
  [1,6,8,14,17,18],
  [2,5,9,10,19,21],
  [3,4,7,13,15,20]] (by decide +kernel)

/-- `H(1, 6) = 18` -/
theorem H_1_6 : IsH 1 6 18 := IsH.of_gap has_1_6 no6
/-- `H(2, 6) = 19` -/
theorem H_2_6 : IsH 2 6 19 := IsH.of_gap has_2_6 no_2_6_18
/-- `H(3, 6) = 21` -/
theorem H_3_6 : IsH 3 6 21 := IsH.of_gap has_3_6 no_3_6_20

end DisjointGolomb
