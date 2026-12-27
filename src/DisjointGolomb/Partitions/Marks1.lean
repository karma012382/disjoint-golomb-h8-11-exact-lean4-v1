import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 1·I]` into `I` rulers with 1 mark for `I = 1..1`, and `H(I, 1) = 1·I` for every `I ≥ 1`.
-/

namespace DisjointGolomb

/-- `[1,1]` is partitioned into 1 Golomb ruler with 1 mark each (found by computer search). -/
theorem partition_1_1 : HasDGR 1 1 1 := chk_has [
  [1]] (by decide +kernel)

theorem seeds_1 : ∀ k, k < 1 → HasDGR (1 + k) 1 ((1 + k) * 1)
  | 0, _ => partition_1_1
  | k + 1, h => absurd (Nat.le_trans h (Nat.le_add_left 1 k)) (Nat.not_succ_le_self (k + 1))

/-- `H(I, 1) = 1·I` for every `I ≥ 1`. -/
theorem H_1_tail (I : Nat) (hI : 1 ≤ I) : IsH I 1 (I * 1) := by
  refine isH_all (Nat.succ_pos 0) (Nat.succ_pos 0) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_1 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
