import DisjointGolomb.Exact.Marks8.Part0
import DisjointGolomb.Exact.Marks8.Part1
import DisjointGolomb.Exact.Marks8.Part2
import DisjointGolomb.Exact.Marks8.Part3
import DisjointGolomb.Exact.Marks8.Part4
import DisjointGolomb.Exact.Marks8.Part5
import DisjointGolomb.Exact.Marks8.Part6

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  `J = 8`: exclusions and exact values for small `I`.
-/

namespace DisjointGolomb

theorem t8_6 : lpG fin8 stop8 st8 D8_6 = true := b8_6
theorem t8_5 : lpG fin8 stop8 st8 D8_5 = true := by
  have h := t8_6
  rw [D8_6_eq] at h
  exact lpGT_join _ _ b8_5 h
theorem t8_4 : lpG fin8 stop8 st8 D8_4 = true := by
  have h := t8_5
  rw [D8_5_eq] at h
  exact lpGT_join _ _ b8_4 h
theorem t8_3 : lpG fin8 stop8 st8 D8_3 = true := by
  have h := t8_4
  rw [D8_4_eq] at h
  exact lpGT_join _ _ b8_3 h
theorem t8_2 : lpG fin8 stop8 st8 D8_2 = true := by
  have h := t8_3
  rw [D8_3_eq] at h
  exact lpGT_join _ _ b8_2 h
theorem t8_1 : lpG fin8 stop8 st8 D8_1 = true := by
  have h := t8_2
  rw [D8_2_eq] at h
  exact lpGT_join _ _ b8_1 h
theorem t8_0 : lpG fin8 stop8 st8 D8_0 = true := by
  have h := t8_1
  rw [D8_1_eq] at h
  exact lpGT_join _ _ b8_0 h

theorem tot8 : tot 185588865343055843730699330613046527803691710355859244521406001412036137096355183187828399259307161456064267372419077521827978082876625281976596205515235403702842620984248625553610250338292203109526277301018491325148802154778267893531757894778779910720644872929280 43 = 378530 := Nat.eq_of_beq_eq_true (by decide +kernel)
theorem his8 : mp (fun x => 43 - x) (34 :: [25,17,11,6,3,1,0]) = [9,18,26,32,37,40,42,43] := eqL_ok (by decide +kernel)

/-- `[1,43]` does not contain 5 disjoint Golomb rulers with 8 marks. -/
theorem no_5_8_43 : ¬ HasDGR 5 8 43 := by
  refine none_big (g' := 34) cov_8 no8 T8 185588865343055843730699330613046527803691710355859244521406001412036137096355183187828399259307161456064267372419077521827978082876625281976596205515235403702842620984248625553610250338292203109526277301018491325148802154778267893531757894778779910720644872929280 12 5 43 91952 P8 (Nat.le_refl _) T8_ok P8_ok P8_le ?_
  rw [tot8, his8, noG_two]
  have h := t8_0
  rw [D8_0_eq, st8_eq] at h
  exact h

/-- `[1,36]` does not contain 2 disjoint Golomb rulers with 8 marks. -/
theorem no_2_8_36 : ¬ HasDGR 2 8 36 :=
  none_of cov_8 0 4 2 36 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- `[1,37]` does not contain 3 disjoint Golomb rulers with 8 marks. -/
theorem no_3_8_37 : ¬ HasDGR 3 8 37 :=
  none_of cov_8 0 6 3 37 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- `[1,40]` does not contain 4 disjoint Golomb rulers with 8 marks. -/
theorem no_4_8_40 : ¬ HasDGR 4 8 40 :=
  none_of cov_8 184050686937984812123777762083019560234669926225130113576852857005809130254776307382031842619247718861472150787922459751706408511465974511355171407498357175905351634024643337263260165503750710376551429803996626613157028198874950478570812715565056 10 4 40 (Nat.le_of_ble_eq_true rfl) (by decide +kernel)

/-- An explicit family. -/
theorem has_1_8 : HasDGR 1 8 35 := chk_has [
  [1,2,5,10,16,23,33,35]] (by decide +kernel)

/-- An explicit family. -/
theorem has_2_8 : HasDGR 2 8 37 := chk_has [
  [1,5,6,18,20,26,29,36],
  [2,4,9,15,25,33,34,37]] (by decide +kernel)

/-- An explicit family. -/
theorem has_3_8 : HasDGR 3 8 38 := chk_has [
  [1,8,11,17,19,31,32,36],
  [2,4,12,13,18,30,33,37],
  [3,5,10,16,26,34,35,38]] (by decide +kernel)

/-- An explicit family. -/
theorem has_4_8 : HasDGR 4 8 41 := chk_has [
  [1,11,13,17,18,26,37,40],
  [2,5,16,24,25,29,31,41],
  [3,7,10,22,27,28,36,38],
  [4,6,14,15,20,32,35,39]] (by decide +kernel)

/-- An explicit family. -/
theorem has_5_8 : HasDGR 5 8 44 := chk_has [
  [1,8,13,14,17,32,34,42],
  [2,11,18,29,30,33,35,43],
  [3,10,15,19,25,36,38,39],
  [4,5,12,26,28,31,37,41],
  [6,7,9,16,21,27,40,44]] (by decide +kernel)

/-- `H(1, 8) = 35` -/
theorem H_1_8 : IsH 1 8 35 := IsH.of_gap has_1_8 no8
/-- `H(2, 8) = 37` -/
theorem H_2_8 : IsH 2 8 37 := IsH.of_gap has_2_8 no_2_8_36
/-- `H(3, 8) = 38` -/
theorem H_3_8 : IsH 3 8 38 := IsH.of_gap has_3_8 no_3_8_37
/-- `H(4, 8) = 41` -/
theorem H_4_8 : IsH 4 8 41 := IsH.of_gap has_4_8 no_4_8_40
/-- `H(5, 8) = 44` -/
theorem H_5_8 : IsH 5 8 44 := IsH.of_gap has_5_8 no_5_8_43

end DisjointGolomb
