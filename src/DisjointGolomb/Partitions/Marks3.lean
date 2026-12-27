import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 3·I]` into `I` rulers with 3 marks for `I = 2..3`, and `H(I, 3) = 3·I` for every `I ≥ 2`.
-/

namespace DisjointGolomb

/-- `[1,6]` is partitioned into 2 Golomb rulers with 3 marks each (found by computer search). -/
theorem partition_2_3 : HasDGR 2 3 6 := chk_has [
  [1,2,4],
  [3,5,6]] (by decide +kernel)

/-- `[1,9]` is partitioned into 3 Golomb rulers with 3 marks each (found by computer search). -/
theorem partition_3_3 : HasDGR 3 3 9 := chk_has [
  [1,2,4],
  [3,5,8],
  [6,7,9]] (by decide +kernel)

theorem seeds_3 : ∀ k, k < 2 → HasDGR (2 + k) 3 ((2 + k) * 3)
  | 0, _ => partition_2_3
  | 1, _ => partition_3_3
  | k + 2, h => absurd (Nat.le_trans h (Nat.le_add_left 2 k)) (Nat.not_succ_le_self (k + 2))

/-- `H(I, 3) = 3·I` for every `I ≥ 2`. -/
theorem H_3_tail (I : Nat) (hI : 2 ≤ I) : IsH I 3 (I * 3) := by
  refine isH_all (Nat.succ_pos 2) (Nat.succ_pos 1) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_3 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
