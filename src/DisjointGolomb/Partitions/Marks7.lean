import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 7·I]` into `I` rulers with 7 marks for `I = 5..9`, and `H(I, 7) = 7·I` for every `I ≥ 5`.
-/

namespace DisjointGolomb

/-- `[1,35]` is partitioned into 5 Golomb rulers with 7 marks each (found by computer search). -/
theorem partition_5_7 : HasDGR 5 7 35 := chk_has [
  [1,5,10,16,23,24,26],
  [2,12,14,25,28,29,34],
  [3,4,11,17,20,22,32],
  [6,9,13,19,21,30,35],
  [7,8,15,18,27,31,33]] (by decide +kernel)

/-- `[1,42]` is partitioned into 6 Golomb rulers with 7 marks each (found by computer search). -/
theorem partition_6_7 : HasDGR 6 7 42 := chk_has [
  [1,2,9,12,32,36,38],
  [3,10,14,23,28,29,31],
  [4,5,7,11,25,34,42],
  [6,15,16,22,30,33,35],
  [8,18,20,21,26,37,41],
  [13,17,19,24,27,39,40]] (by decide +kernel)

/-- `[1,49]` is partitioned into 7 Golomb rulers with 7 marks each (found by computer search). -/
theorem partition_7_7 : HasDGR 7 7 49 := chk_has [
  [1,3,19,24,27,38,44],
  [2,5,12,26,28,37,43],
  [4,11,15,17,32,33,41],
  [6,18,25,31,34,35,49],
  [7,10,20,22,36,42,47],
  [8,13,21,23,39,45,46],
  [9,14,16,29,30,40,48]] (by decide +kernel)

/-- `[1,56]` is partitioned into 8 Golomb rulers with 7 marks each (found by computer search). -/
theorem partition_8_7 : HasDGR 8 7 56 := chk_has [
  [1,11,14,34,35,39,53],
  [2,5,18,42,44,49,50],
  [3,9,36,38,47,54,55],
  [4,19,20,24,27,37,51],
  [6,8,17,21,40,41,46],
  [7,12,16,30,31,33,43],
  [10,15,23,25,29,32,52],
  [13,22,26,28,45,48,56]] (by decide +kernel)

/-- `[1,63]` is partitioned into 9 Golomb rulers with 7 marks each (found by computer search). -/
theorem partition_9_7 : HasDGR 9 7 63 := chk_has [
  [1,7,14,39,43,44,59],
  [2,8,21,35,37,38,42],
  [3,4,18,23,26,36,52],
  [5,10,29,40,49,57,63],
  [6,11,17,30,47,48,62],
  [9,15,16,27,51,55,60],
  [12,19,31,41,45,56,61],
  [13,20,25,28,34,50,54],
  [22,24,32,33,46,53,58]] (by decide +kernel)

theorem seeds_7 : ∀ k, k < 5 → HasDGR (5 + k) 7 ((5 + k) * 7)
  | 0, _ => partition_5_7
  | 1, _ => partition_6_7
  | 2, _ => partition_7_7
  | 3, _ => partition_8_7
  | 4, _ => partition_9_7
  | k + 5, h => absurd (Nat.le_trans h (Nat.le_add_left 5 k)) (Nat.not_succ_le_self (k + 5))

/-- `H(I, 7) = 7·I` for every `I ≥ 5`. -/
theorem H_7_tail (I : Nat) (hI : 5 ≤ I) : IsH I 7 (I * 7) := by
  refine isH_all (Nat.succ_pos 6) (Nat.succ_pos 4) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_7 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
