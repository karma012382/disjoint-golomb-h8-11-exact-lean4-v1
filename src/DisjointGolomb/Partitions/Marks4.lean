import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 4·I]` into `I` rulers with 4 marks for `I = 3..5`, and `H(I, 4) = 4·I` for every `I ≥ 3`.
-/

namespace DisjointGolomb

/-- `[1,12]` is partitioned into 3 Golomb rulers with 4 marks each (found by computer search). -/
theorem partition_3_4 : HasDGR 3 4 12 := chk_has [
  [1,4,5,10],
  [2,3,7,9],
  [6,8,11,12]] (by decide +kernel)

/-- `[1,16]` is partitioned into 4 Golomb rulers with 4 marks each (found by computer search). -/
theorem partition_4_4 : HasDGR 4 4 16 := chk_has [
  [1,4,8,9],
  [2,13,15,16],
  [3,6,7,12],
  [5,10,11,14]] (by decide +kernel)

/-- `[1,20]` is partitioned into 5 Golomb rulers with 4 marks each (found by computer search). -/
theorem partition_5_4 : HasDGR 5 4 20 := chk_has [
  [1,10,14,20],
  [2,11,13,19],
  [3,12,15,16],
  [4,7,8,17],
  [5,6,9,18]] (by decide +kernel)

theorem seeds_4 : ∀ k, k < 3 → HasDGR (3 + k) 4 ((3 + k) * 4)
  | 0, _ => partition_3_4
  | 1, _ => partition_4_4
  | 2, _ => partition_5_4
  | k + 3, h => absurd (Nat.le_trans h (Nat.le_add_left 3 k)) (Nat.not_succ_le_self (k + 3))

/-- `H(I, 4) = 4·I` for every `I ≥ 3`. -/
theorem H_4_tail (I : Nat) (hI : 3 ≤ I) : IsH I 4 (I * 4) := by
  refine isH_all (Nat.succ_pos 3) (Nat.succ_pos 2) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_4 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
