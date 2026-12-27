import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 5·I]` into `I` rulers with 5 marks for `I = 4..7`, and `H(I, 5) = 5·I` for every `I ≥ 4`.
-/

namespace DisjointGolomb

/-- `[1,20]` is partitioned into 4 Golomb rulers with 5 marks each (found by computer search). -/
theorem partition_4_5 : HasDGR 4 5 20 := chk_has [
  [1,11,17,19,20],
  [2,6,12,13,15],
  [3,5,9,10,18],
  [4,7,8,14,16]] (by decide +kernel)

/-- `[1,25]` is partitioned into 5 Golomb rulers with 5 marks each (found by computer search). -/
theorem partition_5_5 : HasDGR 5 5 25 := chk_has [
  [1,4,19,24,25],
  [2,11,12,15,23],
  [3,7,13,14,22],
  [5,10,17,18,20],
  [6,8,9,16,21]] (by decide +kernel)

/-- `[1,30]` is partitioned into 6 Golomb rulers with 5 marks each (found by computer search). -/
theorem partition_6_5 : HasDGR 6 5 30 := chk_has [
  [1,4,6,13,30],
  [2,5,10,12,16],
  [3,7,17,18,24],
  [8,14,22,23,27],
  [9,11,20,25,28],
  [15,19,21,26,29]] (by decide +kernel)

/-- `[1,35]` is partitioned into 7 Golomb rulers with 5 marks each (found by computer search). -/
theorem partition_7_5 : HasDGR 7 5 35 := chk_has [
  [1,28,32,34,35],
  [2,8,18,26,33],
  [3,4,14,17,19],
  [5,12,15,16,30],
  [6,20,21,24,31],
  [7,10,11,23,25],
  [9,13,22,27,29]] (by decide +kernel)

theorem seeds_5 : ∀ k, k < 4 → HasDGR (4 + k) 5 ((4 + k) * 5)
  | 0, _ => partition_4_5
  | 1, _ => partition_5_5
  | 2, _ => partition_6_5
  | 3, _ => partition_7_5
  | k + 4, h => absurd (Nat.le_trans h (Nat.le_add_left 4 k)) (Nat.not_succ_le_self (k + 4))

/-- `H(I, 5) = 5·I` for every `I ≥ 4`. -/
theorem H_5_tail (I : Nat) (hI : 4 ≤ I) : IsH I 5 (I * 5) := by
  refine isH_all (Nat.succ_pos 4) (Nat.succ_pos 3) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_5 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
