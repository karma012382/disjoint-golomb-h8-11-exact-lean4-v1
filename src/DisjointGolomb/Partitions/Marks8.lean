import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 8·I]` into `I` rulers with 8 marks for `I = 6..11`, and `H(I, 8) = 8·I` for every `I ≥ 6`.
-/

namespace DisjointGolomb

/-- `[1,48]` is partitioned into 6 Golomb rulers with 8 marks each (found by computer search). -/
theorem partition_6_8 : HasDGR 6 8 48 := chk_has [
  [1,9,14,16,28,34,37,38],
  [2,3,10,24,26,29,35,39],
  [4,15,20,23,27,33,47,48],
  [5,11,18,19,21,36,40,45],
  [6,7,13,17,22,30,42,44],
  [8,12,25,31,32,41,43,46]] (by decide +kernel)

/-- `[1,56]` is partitioned into 7 Golomb rulers with 8 marks each (found by computer search). -/
theorem partition_7_8 : HasDGR 7 8 56 := chk_has [
  [1,13,17,28,41,42,48,51],
  [2,3,8,20,22,30,46,55],
  [4,12,16,19,29,38,43,49],
  [5,23,24,31,33,36,47,53],
  [6,9,10,26,35,37,45,50],
  [7,18,21,27,39,44,52,54],
  [11,14,15,25,32,34,40,56]] (by decide +kernel)

/-- `[1,64]` is partitioned into 8 Golomb rulers with 8 marks each (found by computer search). -/
theorem partition_8_8 : HasDGR 8 8 64 := chk_has [
  [1,6,7,23,27,34,36,46],
  [2,17,21,22,29,35,58,61],
  [3,5,11,20,31,38,41,63],
  [4,16,24,25,43,49,54,56],
  [8,10,13,19,26,40,48,60],
  [9,12,33,37,42,52,53,59],
  [14,28,30,47,50,51,57,62],
  [15,18,32,39,44,45,55,64]] (by decide +kernel)

/-- `[1,72]` is partitioned into 9 Golomb rulers with 8 marks each (found by computer search). -/
theorem partition_9_8 : HasDGR 9 8 72 := chk_has [
  [1,22,32,35,39,50,58,64],
  [2,11,21,28,33,49,60,62],
  [3,7,17,25,46,48,53,59],
  [4,16,24,34,38,45,70,71],
  [5,6,9,14,27,43,55,66],
  [8,13,29,30,54,57,67,69],
  [10,12,19,23,37,47,52,68],
  [15,31,41,42,44,56,61,65],
  [18,20,26,36,40,51,63,72]] (by decide +kernel)

/-- `[1,80]` is partitioned into 10 Golomb rulers with 8 marks each (found by computer search). -/
theorem partition_10_8 : HasDGR 10 8 80 := chk_has [
  [1,10,18,31,36,47,74,80],
  [2,17,34,39,48,67,68,75],
  [3,13,24,27,43,44,49,76],
  [4,20,23,28,46,56,58,71],
  [5,11,15,30,38,50,52,59],
  [6,21,35,51,54,55,61,79],
  [7,8,19,33,42,63,66,73],
  [9,12,14,41,53,60,77,78],
  [16,26,32,37,57,65,69,72],
  [22,25,29,40,45,62,64,70]] (by decide +kernel)

/-- `[1,88]` is partitioned into 11 Golomb rulers with 8 marks each (found by computer search). -/
theorem partition_11_8 : HasDGR 11 8 88 := chk_has [
  [1,22,25,27,35,66,77,84],
  [2,30,34,37,59,70,79,85],
  [3,7,26,40,46,61,62,64],
  [4,6,15,16,23,60,65,87],
  [5,14,29,36,50,54,56,73],
  [8,28,43,44,49,51,68,82],
  [9,31,42,55,67,71,72,81],
  [10,12,17,20,33,57,58,69],
  [11,18,39,63,75,76,80,86],
  [13,21,24,45,47,74,78,88],
  [19,32,38,41,48,52,53,83]] (by decide +kernel)

theorem seeds_8 : ∀ k, k < 6 → HasDGR (6 + k) 8 ((6 + k) * 8)
  | 0, _ => partition_6_8
  | 1, _ => partition_7_8
  | 2, _ => partition_8_8
  | 3, _ => partition_9_8
  | 4, _ => partition_10_8
  | 5, _ => partition_11_8
  | k + 6, h => absurd (Nat.le_trans h (Nat.le_add_left 6 k)) (Nat.not_succ_le_self (k + 6))

/-- `H(I, 8) = 8·I` for every `I ≥ 6`. -/
theorem H_8_tail (I : Nat) (hI : 6 ≤ I) : IsH I 8 (I * 8) := by
  refine isH_all (Nat.succ_pos 7) (Nat.succ_pos 5) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_8 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
