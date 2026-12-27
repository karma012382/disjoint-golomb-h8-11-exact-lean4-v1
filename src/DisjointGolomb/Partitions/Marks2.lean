import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 2·I]` into `I` rulers with 2 marks for `I = 1..1`, and `H(I, 2) = 2·I` for every `I ≥ 1`.
-/

namespace DisjointGolomb

/-- `[1,2]` is partitioned into 1 Golomb ruler with 2 marks each (found by computer search). -/
theorem partition_1_2 : HasDGR 1 2 2 := chk_has [
  [1,2]] (by decide +kernel)

theorem seeds_2 : ∀ k, k < 1 → HasDGR (1 + k) 2 ((1 + k) * 2)
  | 0, _ => partition_1_2
  | k + 1, h => absurd (Nat.le_trans h (Nat.le_add_left 1 k)) (Nat.not_succ_le_self (k + 1))

/-- `H(I, 2) = 2·I` for every `I ≥ 1`. -/
theorem H_2_tail (I : Nat) (hI : 1 ≤ I) : IsH I 2 (I * 2) := by
  refine isH_all (Nat.succ_pos 1) (Nat.succ_pos 0) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_2 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
