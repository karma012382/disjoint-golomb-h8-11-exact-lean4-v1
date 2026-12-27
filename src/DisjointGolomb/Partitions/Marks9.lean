import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Partitions of `[1, 9·I]` into `I` rulers with 9 marks for `I = 7..13`, and `H(I, 9) = 9·I` for every `I ≥ 7`.
-/

namespace DisjointGolomb

/-- `[1,63]` is partitioned into 7 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_7_9 : HasDGR 7 9 63 := chk_has [
  [1,12,18,26,27,31,47,49,59],
  [2,13,28,33,37,40,50,56,58],
  [3,9,14,21,29,38,48,51,52],
  [4,5,8,24,32,34,39,45,57],
  [6,19,20,23,30,35,53,55,61],
  [7,11,16,22,36,43,44,46,62],
  [10,15,17,25,41,42,54,60,63]] (by decide +kernel)

/-- `[1,72]` is partitioned into 8 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_8_9 : HasDGR 8 9 72 := chk_has [
  [1,9,12,33,35,47,52,53,62],
  [2,4,18,26,38,39,45,56,71],
  [3,14,16,23,28,46,49,50,65],
  [5,10,20,37,41,43,44,55,63],
  [6,17,22,24,34,48,61,67,70],
  [7,11,25,27,36,51,58,59,64],
  [8,13,29,30,42,57,60,66,68],
  [15,19,21,31,32,40,54,69,72]] (by decide +kernel)

/-- `[1,81]` is partitioned into 9 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_9_9 : HasDGR 9 9 81 := chk_has [
  [1,9,10,21,37,44,50,76,81],
  [2,18,19,28,46,48,52,60,71],
  [3,15,31,35,36,62,65,73,75],
  [4,11,17,29,34,55,56,58,66],
  [5,6,26,43,45,51,67,74,78],
  [7,23,24,30,33,38,57,68,70],
  [8,12,14,40,49,54,61,69,79],
  [13,20,22,25,47,53,63,64,77],
  [16,27,32,39,41,42,59,72,80]] (by decide +kernel)

/-- `[1,90]` is partitioned into 10 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_10_9 : HasDGR 10 9 90 := chk_has [
  [1,9,12,29,45,50,75,79,85],
  [2,3,11,30,40,46,60,64,86],
  [4,5,27,35,53,55,74,80,89],
  [6,18,25,26,39,43,69,78,84],
  [7,19,28,44,47,51,71,77,82],
  [8,16,32,38,42,61,70,73,88],
  [10,15,21,24,31,57,59,72,76],
  [13,23,36,54,62,63,66,68,83],
  [14,20,37,41,49,56,65,67,87],
  [17,22,33,34,48,52,58,81,90]] (by decide +kernel)

/-- `[1,99]` is partitioned into 11 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_11_9 : HasDGR 11 9 99 := chk_has [
  [1,12,24,27,65,66,71,73,93],
  [2,13,16,56,64,69,81,91,97],
  [3,10,47,59,60,62,70,86,90],
  [4,17,44,58,67,77,88,89,95],
  [5,19,29,30,32,36,51,80,85],
  [6,9,22,28,46,48,63,75,84],
  [7,14,23,31,43,53,68,74,87],
  [8,20,33,41,50,52,72,76,99],
  [11,21,34,40,42,54,78,79,96],
  [15,25,26,39,55,57,61,82,94],
  [18,35,37,38,45,49,83,92,98]] (by decide +kernel)

/-- `[1,108]` is partitioned into 12 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_12_9 : HasDGR 12 9 108 := chk_has [
  [1,25,67,71,72,85,92,102,108],
  [2,4,10,33,44,49,70,97,98],
  [3,17,19,43,52,55,63,73,80],
  [5,20,28,61,64,65,75,95,104],
  [6,22,24,39,50,59,86,99,105],
  [7,14,36,42,47,78,79,88,91],
  [8,11,31,32,48,62,77,84,96],
  [9,34,41,60,69,83,87,89,100],
  [12,15,51,53,58,68,74,82,93],
  [13,21,27,37,40,57,66,106,107],
  [16,18,26,29,30,45,54,94,101],
  [23,35,38,46,56,76,81,90,103]] (by decide +kernel)

/-- `[1,117]` is partitioned into 13 Golomb rulers with 9 marks each (found by computer search). -/
theorem partition_13_9 : HasDGR 13 9 117 := chk_has [
  [1,5,47,53,77,84,86,98,106],
  [2,22,38,45,79,92,111,114,116],
  [3,13,20,49,52,75,89,108,113],
  [4,35,40,41,60,63,93,102,104],
  [6,31,44,48,58,59,64,99,107],
  [7,10,15,43,55,65,96,97,117],
  [8,25,34,66,70,81,82,105,110],
  [9,18,19,54,62,74,78,85,103],
  [11,21,23,50,51,57,72,83,88],
  [12,26,32,33,42,61,76,101,109],
  [14,29,36,67,71,80,94,100,112],
  [16,24,27,39,46,56,90,91,95],
  [17,28,30,37,68,69,73,87,115]] (by decide +kernel)

theorem seeds_9 : ∀ k, k < 7 → HasDGR (7 + k) 9 ((7 + k) * 9)
  | 0, _ => partition_7_9
  | 1, _ => partition_8_9
  | 2, _ => partition_9_9
  | 3, _ => partition_10_9
  | 4, _ => partition_11_9
  | 5, _ => partition_12_9
  | 6, _ => partition_13_9
  | k + 7, h => absurd (Nat.le_trans h (Nat.le_add_left 7 k)) (Nat.not_succ_le_self (k + 7))

/-- `H(I, 9) = 9·I` for every `I ≥ 7`. -/
theorem H_9_tail (I : Nat) (hI : 7 ≤ I) : IsH I 9 (I * 9) := by
  refine isH_all (Nat.succ_pos 8) (Nat.succ_pos 6) (fun i h1 h2 => ?_) I hI
  match Nat.le.dest h1 with
  | ⟨k, e⟩ =>
    subst e
    exact seeds_9 k (lt_of_add_lt_add_left h2)

end DisjointGolomb
