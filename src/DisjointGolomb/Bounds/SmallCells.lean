import DisjointGolomb.Bounds.LargeCells
import DisjointGolomb.Partitions.Marks9
import DisjointGolomb.Partitions.Marks10
import DisjointGolomb.Partitions.Marks11
import DisjointGolomb.Partitions.Marks12

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  The small cells `J = 9..13`: explicit families checked by the kernel, conditional exact values, and the columns
  `J = 9..12`.
  The hypotheses `¬ HasDGR I J (N-1)` are results of the exhaustive C computation in `search/`; they are not proved
  in Lean.
-/

namespace DisjointGolomb

/-- One Golomb ruler with 9 marks inside `[1,45]`. -/
theorem has_1_9_45 : HasDGR 1 9 45 := chk_has [
  [1,2,6,13,26,28,36,42,45]] (by decide +kernel)

/-- Conditional: if `[1,44]` does not suffice then `H(1, 9) = 45`. -/
theorem H_1_9_of_excluded (h : ¬ HasDGR 1 9 44) : IsH 1 9 45 := IsH.of_gap has_1_9_45 h

/-- 2 disjoint Golomb rulers with 9 marks each inside `[1,46]`. -/
theorem has_2_9_46 : HasDGR 2 9 46 := chk_has [
  [1,4,10,18,20,33,40,44,45],
  [2,3,7,14,27,29,37,43,46]] (by decide +kernel)

/-- Conditional: if `[1,45]` does not suffice then `H(2, 9) = 46`. -/
theorem H_2_9_of_excluded (h : ¬ HasDGR 2 9 45) : IsH 2 9 46 := IsH.of_gap has_2_9_46 h

/-- 3 disjoint Golomb rulers with 9 marks each inside `[1,49]`. -/
theorem has_3_9_49 : HasDGR 3 9 49 := chk_has [
  [1,4,10,18,20,33,40,44,45],
  [2,6,8,15,29,30,41,46,49],
  [3,5,9,16,21,24,38,47,48]] (by decide +kernel)

/-- Conditional: if `[1,48]` does not suffice then `H(3, 9) = 49`. -/
theorem H_3_9_of_excluded (h : ¬ HasDGR 3 9 48) : IsH 3 9 49 := IsH.of_gap has_3_9_49 h

/-- 4 disjoint Golomb rulers with 9 marks each inside `[1,52]`. -/
theorem has_4_9_52 : HasDGR 4 9 52 := chk_has [
  [1,2,8,19,28,32,42,44,47],
  [3,4,7,16,27,33,41,43,48],
  [5,10,12,20,26,37,46,49,50],
  [6,9,11,21,25,34,45,51,52]] (by decide +kernel)

/-- Conditional: if `[1,51]` does not suffice then `H(4, 9) = 52`. -/
theorem H_4_9_of_excluded (h : ¬ HasDGR 4 9 51) : IsH 4 9 52 := IsH.of_gap has_4_9_52 h

/-- 5 disjoint Golomb rulers with 9 marks each inside `[1,54]`. -/
theorem has_5_9_54 : HasDGR 5 9 54 := chk_has [
  [1,14,17,19,31,39,40,46,50],
  [2,8,9,18,32,36,44,47,49],
  [3,7,12,13,26,34,37,52,54],
  [4,5,11,16,25,33,35,48,51],
  [6,10,15,22,28,42,43,45,53]] (by decide +kernel)

/-- Conditional: if `[1,53]` does not suffice then `H(5, 9) = 54`. -/
theorem H_5_9_of_excluded (h : ¬ HasDGR 5 9 53) : IsH 5 9 54 := IsH.of_gap has_5_9_54 h

/-- 6 disjoint Golomb rulers with 9 marks each inside `[1,58]`. -/
theorem has_6_9_58 : HasDGR 6 9 58 := chk_has [
  [1,11,15,30,33,35,41,42,58],
  [2,10,20,22,23,39,45,50,54],
  [3,9,18,25,29,43,46,48,56],
  [4,12,14,17,31,37,38,49,53],
  [5,8,13,27,34,36,40,51,52],
  [6,7,16,21,24,28,44,55,57]] (by decide +kernel)

/-- Conditional: if `[1,57]` does not suffice then `H(6, 9) = 58`. -/
theorem H_6_9_of_excluded (h : ¬ HasDGR 6 9 57) : IsH 6 9 58 := IsH.of_gap has_6_9_58 h

/-- One Golomb ruler with 10 marks inside `[1,56]`. -/
theorem has_1_10_56 : HasDGR 1 10 56 := chk_has [
  [1,2,7,11,24,27,35,42,54,56]] (by decide +kernel)

/-- Conditional: if `[1,55]` does not suffice then `H(1, 10) = 56`. -/
theorem H_1_10_of_excluded (h : ¬ HasDGR 1 10 55) : IsH 1 10 56 := IsH.of_gap has_1_10_56 h

/-- 2 disjoint Golomb rulers with 10 marks each inside `[1,59]`. -/
theorem has_2_10_59 : HasDGR 2 10 59 := chk_has [
  [1,2,7,11,24,27,35,42,54,56],
  [4,6,18,25,33,36,49,53,58,59]] (by decide +kernel)

/-- Conditional: if `[1,58]` does not suffice then `H(2, 10) = 59`. -/
theorem H_2_10_of_excluded (h : ¬ HasDGR 2 10 58) : IsH 2 10 59 := IsH.of_gap has_2_10_59 h

/-- 3 disjoint Golomb rulers with 10 marks each inside `[1,61]`. -/
theorem has_3_10_61 : HasDGR 3 10 61 := chk_has [
  [1,3,15,22,30,33,46,50,55,56],
  [2,4,17,23,24,34,48,52,57,60],
  [6,7,12,16,29,32,40,47,59,61]] (by decide +kernel)

/-- Conditional: if `[1,60]` does not suffice then `H(3, 10) = 61`. -/
theorem H_3_10_of_excluded (h : ¬ HasDGR 3 10 60) : IsH 3 10 61 := IsH.of_gap has_3_10_61 h

/-- 4 disjoint Golomb rulers with 10 marks each inside `[1,64]`. -/
theorem has_4_10_64 : HasDGR 4 10 64 := chk_has [
  [1,11,19,28,33,44,56,57,59,63],
  [2,6,8,9,21,32,37,46,54,64],
  [3,5,18,24,25,35,49,53,58,61],
  [4,7,12,16,30,40,41,47,60,62]] (by decide +kernel)

/-- Conditional: if `[1,63]` does not suffice then `H(4, 10) = 64`. -/
theorem H_4_10_of_excluded (h : ¬ HasDGR 4 10 63) : IsH 4 10 64 := IsH.of_gap has_4_10_64 h

/-- 5 disjoint Golomb rulers with 10 marks each inside `[1,67]`. -/
theorem has_5_10_67 : HasDGR 5 10 67 := chk_has [
  [1,12,21,27,28,46,50,58,60,63],
  [2,4,16,23,31,34,47,51,56,57],
  [3,7,15,17,20,38,39,45,54,65],
  [5,8,10,19,25,29,41,59,66,67],
  [6,9,14,18,32,42,43,49,62,64]] (by decide +kernel)

/-- Conditional: if `[1,66]` does not suffice then `H(5, 10) = 67`. -/
theorem H_5_10_of_excluded (h : ¬ HasDGR 5 10 66) : IsH 5 10 67 := IsH.of_gap has_5_10_67 h

/-- 6 disjoint Golomb rulers with 10 marks each inside `[1,70]`. -/
theorem has_6_10_70 : HasDGR 6 10 70 := chk_has [
  [1,3,17,23,24,34,49,53,58,61],
  [2,8,21,26,30,42,56,57,59,67],
  [4,12,14,15,29,41,45,50,63,69],
  [5,7,11,19,20,39,44,55,62,65],
  [6,9,16,27,32,51,52,60,64,66],
  [10,13,18,22,37,47,48,54,68,70]] (by decide +kernel)

/-- Conditional: if `[1,69]` does not suffice then `H(6, 10) = 70`. -/
theorem H_6_10_of_excluded (h : ¬ HasDGR 6 10 69) : IsH 6 10 70 := IsH.of_gap has_6_10_70 h

/-- 7 disjoint Golomb rulers with 10 marks each inside `[1,74]`. -/
theorem has_7_10_74 : HasDGR 7 10 74 := chk_has [
  [1,3,17,24,39,49,52,57,58,69],
  [2,18,25,28,36,40,53,67,72,73],
  [4,12,13,19,31,42,44,47,64,68],
  [5,7,22,23,29,32,43,62,66,74],
  [6,8,20,27,35,38,51,55,60,61],
  [9,10,16,26,45,48,50,59,63,71],
  [11,14,15,21,33,41,54,56,65,70]] (by decide +kernel)

/-- Conditional: if `[1,73]` does not suffice then `H(7, 10) = 74`. -/
theorem H_7_10_of_excluded (h : ¬ HasDGR 7 10 73) : IsH 7 10 74 := IsH.of_gap has_7_10_74 h

/-- One Golomb ruler with 11 marks inside `[1,73]`. -/
theorem has_1_11_73 : HasDGR 1 11 73 := chk_has [
  [1,2,10,20,25,32,53,57,59,70,73]] (by decide +kernel)

/-- Conditional: if `[1,72]` does not suffice then `H(1, 11) = 73`. -/
theorem H_1_11_of_excluded (h : ¬ HasDGR 1 11 72) : IsH 1 11 73 := IsH.of_gap has_1_11_73 h

/-- 2 disjoint Golomb rulers with 11 marks each inside `[1,75]`. -/
theorem has_2_11_75 : HasDGR 2 11 75 := chk_has [
  [1,2,10,20,25,32,53,57,59,70,73],
  [3,6,17,19,23,44,51,56,66,74,75]] (by decide +kernel)

/-- Conditional: if `[1,74]` does not suffice then `H(2, 11) = 75`. -/
theorem H_2_11_of_excluded (h : ¬ HasDGR 2 11 74) : IsH 2 11 75 := IsH.of_gap has_2_11_75 h

/-- 3 disjoint Golomb rulers with 11 marks each inside `[1,77]`. -/
theorem has_3_11_77 : HasDGR 3 11 77 := chk_has [
  [1,7,8,18,32,45,47,65,68,73,77],
  [2,3,11,21,26,33,54,58,60,71,74],
  [4,6,12,22,29,43,48,63,72,75,76]] (by decide +kernel)

/-- Conditional: if `[1,76]` does not suffice then `H(3, 11) = 77`. -/
theorem H_3_11_of_excluded (h : ¬ HasDGR 3 11 76) : IsH 3 11 77 := IsH.of_gap has_3_11_77 h

/-- 4 disjoint Golomb rulers with 11 marks each inside `[1,80]`. -/
theorem has_4_11_80 : HasDGR 4 11 80 := chk_has [
  [1,8,10,16,26,45,48,59,71,72,76],
  [2,7,9,13,33,43,51,52,65,68,80],
  [3,11,14,20,27,42,54,56,74,75,79],
  [4,6,12,29,44,47,57,66,73,77,78]] (by decide +kernel)

/-- Conditional: if `[1,79]` does not suffice then `H(4, 11) = 80`. -/
theorem H_4_11_of_excluded (h : ¬ HasDGR 4 11 79) : IsH 4 11 80 := IsH.of_gap has_4_11_80 h

/-- 5 disjoint Golomb rulers with 11 marks each inside `[1,82]`. -/
theorem has_5_11_82 : HasDGR 5 11 82 := chk_has [
  [1,13,15,19,20,35,44,61,71,74,82],
  [2,9,21,25,42,43,52,67,72,78,80],
  [3,5,10,18,32,36,57,60,66,76,77],
  [4,6,12,17,31,46,49,53,69,70,79],
  [7,8,11,16,30,37,48,50,65,75,81]] (by decide +kernel)

/-- Conditional: if `[1,81]` does not suffice then `H(5, 11) = 82`. -/
theorem H_5_11_of_excluded (h : ¬ HasDGR 5 11 81) : IsH 5 11 82 := IsH.of_gap has_5_11_82 h

/-- 6 disjoint Golomb rulers with 11 marks each inside `[1,85]`. -/
theorem has_6_11_85 : HasDGR 6 11 85 := chk_has [
  [1,3,12,29,30,35,43,65,68,80,84],
  [2,13,15,23,41,50,55,56,72,75,79],
  [4,8,14,19,22,45,47,54,66,67,83],
  [5,10,16,24,25,46,48,64,74,77,81],
  [6,11,18,28,36,39,62,63,76,78,82],
  [7,9,17,26,31,37,44,69,70,73,85]] (by decide +kernel)

/-- Conditional: if `[1,84]` does not suffice then `H(6, 11) = 85`. -/
theorem H_6_11_of_excluded (h : ¬ HasDGR 6 11 84) : IsH 6 11 85 := IsH.of_gap has_6_11_85 h

/-- 7 disjoint Golomb rulers with 11 marks each inside `[1,88]`. -/
theorem has_7_11_88 : HasDGR 7 11 88 := chk_has [
  [1,5,6,12,32,41,51,53,66,69,83],
  [2,9,25,26,28,39,59,64,68,74,86],
  [3,8,24,30,33,37,47,65,73,84,85],
  [4,16,19,20,45,52,58,63,72,80,82],
  [7,10,21,23,27,48,55,60,70,78,79],
  [11,15,18,34,35,40,49,67,75,77,88],
  [13,14,17,22,36,43,54,56,71,81,87]] (by decide +kernel)

/-- Conditional: if `[1,87]` does not suffice then `H(7, 11) = 88`. -/
theorem H_7_11_of_excluded (h : ¬ HasDGR 7 11 87) : IsH 7 11 88 := IsH.of_gap has_7_11_88 h

/-- One Golomb ruler with 12 marks inside `[1,86]`. -/
theorem has_1_12_86 : HasDGR 1 12 86 := chk_has [
  [1,3,7,25,30,41,44,56,69,76,77,86]] (by decide +kernel)

/-- Conditional: if `[1,85]` does not suffice then `H(1, 12) = 86`. -/
theorem H_1_12_of_excluded (h : ¬ HasDGR 1 12 85) : IsH 1 12 86 := IsH.of_gap has_1_12_86 h

/-- 2 disjoint Golomb rulers with 12 marks each inside `[1,89]`. -/
theorem has_2_12_89 : HasDGR 2 12 89 := chk_has [
  [1,3,7,25,30,41,44,56,69,76,77,86],
  [4,13,14,21,34,46,49,60,65,83,87,89]] (by decide +kernel)

/-- Conditional: if `[1,88]` does not suffice then `H(2, 12) = 89`. -/
theorem H_2_12_of_excluded (h : ¬ HasDGR 2 12 88) : IsH 2 12 89 := IsH.of_gap has_2_12_89 h

/-- 3 disjoint Golomb rulers with 12 marks each inside `[1,92]`. -/
theorem has_3_12_92 : HasDGR 3 12 92 := chk_has [
  [1,5,19,27,36,38,39,63,68,78,84,91],
  [2,9,15,25,30,54,55,57,66,74,88,92],
  [4,6,10,28,33,44,47,59,72,79,80,89]] (by decide +kernel)

/-- Conditional: if `[1,91]` does not suffice then `H(3, 12) = 92`. -/
theorem H_3_12_of_excluded (h : ¬ HasDGR 3 12 91) : IsH 3 12 92 := IsH.of_gap has_3_12_92 h

/-- 4 disjoint Golomb rulers with 12 marks each inside `[1,96]`. -/
theorem has_4_12_96 : HasDGR 4 12 96 := chk_has [
  [1,6,8,17,23,31,43,64,67,77,95,96],
  [2,3,12,15,32,40,47,66,71,87,89,93],
  [5,7,11,29,34,45,48,60,73,80,81,90],
  [9,18,19,26,39,51,54,65,70,88,92,94]] (by decide +kernel)

/-- Conditional: if `[1,95]` does not suffice then `H(4, 12) = 96`. -/
theorem H_4_12_of_excluded (h : ¬ HasDGR 4 12 95) : IsH 4 12 96 := IsH.of_gap has_4_12_96 h

/-- 5 disjoint Golomb rulers with 12 marks each inside `[1,98]`. -/
theorem has_5_12_98 : HasDGR 5 12 98 := chk_has [
  [1,7,8,10,29,43,54,58,74,84,92,97],
  [2,12,16,18,25,40,59,70,71,88,91,96],
  [3,5,15,26,33,39,53,68,85,90,93,94],
  [4,13,14,21,34,46,49,60,65,83,87,89],
  [6,9,11,20,36,37,44,57,76,80,86,98]] (by decide +kernel)

/-- Conditional: if `[1,97]` does not suffice then `H(5, 12) = 98`. -/
theorem H_5_12_of_excluded (h : ¬ HasDGR 5 12 97) : IsH 5 12 98 := IsH.of_gap has_5_12_98 h

/-- 6 disjoint Golomb rulers with 12 marks each inside `[1,101]`. -/
theorem has_6_12_101 : HasDGR 6 12 101 := chk_has [
  [1,4,14,29,43,49,75,79,80,87,96,98],
  [2,3,17,27,47,54,60,63,65,82,86,94],
  [5,10,13,20,24,41,50,66,68,88,100,101],
  [6,15,16,23,36,48,51,62,67,85,89,91],
  [7,11,25,33,42,44,45,69,74,84,90,97],
  [8,9,18,21,38,46,53,72,77,93,95,99]] (by decide +kernel)

/-- Conditional: if `[1,100]` does not suffice then `H(6, 12) = 101`. -/
theorem H_6_12_of_excluded (h : ¬ HasDGR 6 12 100) : IsH 6 12 101 := IsH.of_gap has_6_12_101 h

/-- 7 disjoint Golomb rulers with 12 marks each inside `[1,105]`. -/
theorem has_7_12_105 : HasDGR 7 12 105 := chk_has [
  [1,11,12,18,42,57,60,62,76,85,89,97],
  [2,10,22,28,43,44,68,81,91,95,98,100],
  [3,15,21,25,50,65,67,74,88,93,101,104],
  [4,16,30,32,33,40,53,71,75,80,86,105],
  [5,7,8,17,31,49,56,64,77,83,94,99],
  [6,13,19,29,34,58,59,61,70,78,92,96],
  [9,23,35,41,45,52,54,79,82,87,102,103]] (by decide +kernel)

/-- Conditional: if `[1,104]` does not suffice then `H(7, 12) = 105`. -/
theorem H_7_12_of_excluded (h : ¬ HasDGR 7 12 104) : IsH 7 12 105 := IsH.of_gap has_7_12_105 h

/-- One Golomb ruler with 13 marks inside `[1,107]`. -/
theorem has_1_13_107 : HasDGR 1 13 107 := chk_has [
  [1,3,6,26,38,44,60,71,86,90,99,100,107]] (by decide +kernel)

/-- Conditional: if `[1,106]` does not suffice then `H(1, 13) = 107`. -/
theorem H_1_13_of_excluded (h : ¬ HasDGR 1 13 106) : IsH 1 13 107 := IsH.of_gap has_1_13_107 h

/-- 2 disjoint Golomb rulers with 13 marks each inside `[1,108]`. -/
theorem has_2_13_108 : HasDGR 2 13 108 := chk_has [
  [1,8,9,18,22,37,48,64,70,82,102,105,107],
  [2,4,7,27,39,45,61,72,87,91,100,101,108]] (by decide +kernel)

/-- Conditional: if `[1,107]` does not suffice then `H(2, 13) = 108`. -/
theorem H_2_13_of_excluded (h : ¬ HasDGR 2 13 107) : IsH 2 13 108 := IsH.of_gap has_2_13_108 h

/-- 3 disjoint Golomb rulers with 13 marks each inside `[1,113]`. -/
theorem has_3_13_113 : HasDGR 3 13 113 := chk_has [
  [1,5,7,17,32,45,62,71,91,94,105,112,113],
  [3,10,11,20,24,39,50,66,72,84,104,107,109],
  [4,6,9,29,41,47,63,74,89,93,102,103,110]] (by decide +kernel)

/-- Conditional: if `[1,112]` does not suffice then `H(3, 13) = 113`. -/
theorem H_3_13_of_excluded (h : ¬ HasDGR 3 13 112) : IsH 3 13 113 := IsH.of_gap has_3_13_113 h

/-- 4 disjoint Golomb rulers with 13 marks each inside `[1,115]`. -/
theorem has_4_13_115 : HasDGR 4 13 115 := chk_has [
  [1,7,12,20,34,38,62,63,78,98,101,108,110],
  [2,3,9,31,41,56,65,82,86,100,102,105,113],
  [4,10,22,23,27,43,53,68,75,77,104,112,115],
  [5,6,15,32,40,52,55,71,85,103,107,109,114]] (by decide +kernel)

/-- Conditional: if `[1,114]` does not suffice then `H(4, 13) = 115`. -/
theorem H_4_13_of_excluded (h : ¬ HasDGR 4 13 114) : IsH 4 13 115 := IsH.of_gap has_4_13_115 h

/-- 5 disjoint Golomb rulers with 13 marks each inside `[1,118]`. -/
theorem has_5_13_118 : HasDGR 5 13 118 := chk_has [
  [1,16,22,30,42,52,55,86,90,95,97,113,114],
  [2,4,7,27,39,45,61,72,87,91,100,101,108],
  [3,11,12,23,26,28,47,57,75,79,105,112,118],
  [5,9,14,17,41,43,56,62,76,99,106,116,117],
  [6,8,15,18,38,53,54,78,82,96,104,109,115]] (by decide +kernel)

/-- Conditional: if `[1,117]` does not suffice then `H(5, 13) = 118`. -/
theorem H_5_13_of_excluded (h : ¬ HasDGR 5 13 117) : IsH 5 13 118 := IsH.of_gap has_5_13_118 h

/-- 6 disjoint Golomb rulers with 13 marks each inside `[1,121]`. -/
theorem has_6_13_121 : HasDGR 6 13 121 := chk_has [
  [1,16,22,30,42,52,55,86,90,95,97,113,114],
  [2,11,17,18,36,40,68,73,85,99,109,112,120],
  [3,6,7,19,29,34,59,67,76,78,96,110,117],
  [4,5,12,26,35,45,63,69,89,101,105,116,118],
  [8,9,15,37,47,62,71,88,92,106,108,111,119],
  [10,13,21,48,50,57,72,82,98,102,103,115,121]] (by decide +kernel)

/-- Conditional: if `[1,120]` does not suffice then `H(6, 13) = 121`. -/
theorem H_6_13_of_excluded (h : ¬ HasDGR 6 13 120) : IsH 6 13 121 := IsH.of_gap has_6_13_121 h

/-- 7 disjoint Golomb rulers with 13 marks each inside `[1,124]`. -/
theorem has_7_13_124 : HasDGR 7 13 124 := chk_has [
  [1,3,13,16,22,27,44,62,78,82,107,114,115],
  [2,9,18,24,32,50,51,61,63,97,101,118,121],
  [4,19,25,33,45,55,58,89,93,98,100,116,117],
  [5,14,31,41,46,66,69,90,106,108,112,119,120],
  [6,8,15,20,40,56,57,80,84,102,110,113,123],
  [7,10,17,21,23,42,54,76,81,96,104,105,122],
  [11,12,28,30,35,39,70,73,83,95,103,109,124]] (by decide +kernel)

/-- Conditional: if `[1,123]` does not suffice then `H(7, 13) = 124`. -/
theorem H_7_13_of_excluded (h : ¬ HasDGR 7 13 123) : IsH 7 13 124 := IsH.of_gap has_7_13_124 h

/-- The whole column `J = 9`, conditional on the exclusions for its 6 small cells. -/
theorem column_9_of_excluded (h1 : ¬ HasDGR 1 9 44) (h2 : ¬ HasDGR 2 9 45) (h3 : ¬ HasDGR 3 9 48) (h4 : ¬ HasDGR 4 9 51) (h5 : ¬ HasDGR 5 9 53) (h6 : ¬ HasDGR 6 9 57) :
    IsH 1 9 45 ∧ IsH 2 9 46 ∧ IsH 3 9 49 ∧ IsH 4 9 52 ∧ IsH 5 9 54 ∧ IsH 6 9 58 ∧ ∀ I, 7 ≤ I → IsH I 9 (I * 9) :=
  ⟨H_1_9_of_excluded h1, H_2_9_of_excluded h2, H_3_9_of_excluded h3, H_4_9_of_excluded h4, H_5_9_of_excluded h5, H_6_9_of_excluded h6, H_9_tail⟩

/-- The whole column `J = 10`, conditional on the exclusions for its 7 small cells. -/
theorem column_10_of_excluded (h1 : ¬ HasDGR 1 10 55) (h2 : ¬ HasDGR 2 10 58) (h3 : ¬ HasDGR 3 10 60) (h4 : ¬ HasDGR 4 10 63) (h5 : ¬ HasDGR 5 10 66) (h6 : ¬ HasDGR 6 10 69) (h7 : ¬ HasDGR 7 10 73) :
    IsH 1 10 56 ∧ IsH 2 10 59 ∧ IsH 3 10 61 ∧ IsH 4 10 64 ∧ IsH 5 10 67 ∧ IsH 6 10 70 ∧ IsH 7 10 74 ∧ ∀ I, 8 ≤ I → IsH I 10 (I * 10) :=
  ⟨H_1_10_of_excluded h1, H_2_10_of_excluded h2, H_3_10_of_excluded h3, H_4_10_of_excluded h4, H_5_10_of_excluded h5, H_6_10_of_excluded h6, H_7_10_of_excluded h7, H_10_tail⟩

/-- The whole column `J = 11`, conditional on the exclusions for its 8 small cells. -/
theorem column_11_of_excluded (h1 : ¬ HasDGR 1 11 72) (h2 : ¬ HasDGR 2 11 74) (h3 : ¬ HasDGR 3 11 76) (h4 : ¬ HasDGR 4 11 79) (h5 : ¬ HasDGR 5 11 81) (h6 : ¬ HasDGR 6 11 84) (h7 : ¬ HasDGR 7 11 87) (h8 : ¬ HasDGR 8 11 92) :
    IsH 1 11 73 ∧ IsH 2 11 75 ∧ IsH 3 11 77 ∧ IsH 4 11 80 ∧ IsH 5 11 82 ∧ IsH 6 11 85 ∧ IsH 7 11 88 ∧ IsH 8 11 93 ∧ ∀ I, 9 ≤ I → IsH I 11 (I * 11) :=
  ⟨H_1_11_of_excluded h1, H_2_11_of_excluded h2, H_3_11_of_excluded h3, H_4_11_of_excluded h4, H_5_11_of_excluded h5, H_6_11_of_excluded h6, H_7_11_of_excluded h7, H_8_11_of_excluded h8, H_11_tail⟩

/-- The whole column `J = 12`, conditional on the exclusions for its 9 small cells. -/
theorem column_12_of_excluded (h1 : ¬ HasDGR 1 12 85) (h2 : ¬ HasDGR 2 12 88) (h3 : ¬ HasDGR 3 12 91) (h4 : ¬ HasDGR 4 12 95) (h5 : ¬ HasDGR 5 12 97) (h6 : ¬ HasDGR 6 12 100) (h7 : ¬ HasDGR 7 12 104) (h8 : ¬ HasDGR 8 12 107) (h9 : ¬ HasDGR 9 12 112) :
    IsH 1 12 86 ∧ IsH 2 12 89 ∧ IsH 3 12 92 ∧ IsH 4 12 96 ∧ IsH 5 12 98 ∧ IsH 6 12 101 ∧ IsH 7 12 105 ∧ IsH 8 12 108 ∧ IsH 9 12 113 ∧ ∀ I, 10 ≤ I → IsH I 12 (I * 12) :=
  ⟨H_1_12_of_excluded h1, H_2_12_of_excluded h2, H_3_12_of_excluded h3, H_4_12_of_excluded h4, H_5_12_of_excluded h5, H_6_12_of_excluded h6, H_7_12_of_excluded h7, H_8_12_of_excluded h8, H_9_12_of_excluded h9, H_12_tail⟩

end DisjointGolomb
