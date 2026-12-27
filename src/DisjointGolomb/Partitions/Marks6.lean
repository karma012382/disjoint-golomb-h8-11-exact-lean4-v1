import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 6·I]` into `I` rulers with 6 marks for `I = 4..7`, and `H(I, 6) = 6·I` for every `I ≥ 4`.
-/

namespace DisjointGolomb

/-- `[1,24]` is partitioned into 4 Golomb rulers with 6 marks each (found by computer search). -/
theorem partition_4_6 : HasDGR 4 6 24 := chk_has [
  [1,5,7,14,17,22],
  [2,6,13,15,16,21],
  [3,8,11,18,20,24],
  [4,9,10,12,19,23]] (by decide +kernel)

/-- `[1,30]` is partitioned into 5 Golomb rulers with 6 marks each (found by computer search). -/
theorem partition_5_6 : HasDGR 5 6 30 := chk_has [
  [1,6,8,17,20,21],
  [2,14,15,23,25,29],
  [3,10,11,16,28,30],
  [4,9,12,13,24,26],
  [5,7,18,19,22,27]] (by decide +kernel)

/-- `[1,36]` is partitioned into 6 Golomb rulers with 6 marks each (found by computer search). -/
theorem partition_6_6 : HasDGR 6 6 36 := chk_has [
  [1,5,12,14,15,36],
  [2,16,22,23,27,35],
  [3,11,13,17,29,30],
  [4,6,10,18,21,31],
  [7,8,20,24,26,34],
  [9,19,25,28,32,33]] (by decide +kernel)

/-- `[1,42]` is partitioned into 7 Golomb rulers with 6 marks each (found by computer search). -/
theorem partition_7_6 : HasDGR 7 6 42 := chk_has [
  [1,4,5,35,40,42],
  [2,11,17,18,29,31],
  [3,10,19,22,24,37],
  [6,16,21,27,28,41],
  [7,9,13,23,26,34],
  [8,12,14,25,32,33],
  [15,20,30,36,38,39]] (by decide +kernel)

theorem seeds_6 : ∀ k, k < 4 → HasDGR (4 + k) 6 ((4 + k) * 6)
  | 0, _ => partition_4_6
  | 1, _ => partition_5_6
  | 2, _ => partition_6_6
  | 3, _ => partition_7_6
  | k + 4, h => absurd (Nat.le_trans h (Nat.le_add_left 4 k)) (Nat.not_succ_le_self (k + 4))

/-- `H(I, 6) = 6·I` for every `I ≥ 4`. -/
theorem H_6_tail (I : Nat) (hI : 4 ≤ I) : IsH I 6 (I * 6) := by
  refine isH_all (Nat.succ_pos 5) (Nat.succ_pos 3) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_6 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
