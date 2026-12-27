import DisjointGolomb.Search.Tables

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Lower bounds for the length of a single ruler: `[1, g_J]` contains no Golomb ruler with `J` marks for `J ≤ 8`,
  where `g = 0,1,3,6,11,17,25,34`.
-/

namespace DisjointGolomb

theorem no1 : ¬ HasDGR 1 1 0 := fun h => Nat.not_succ_le_self 0 h.count_le
theorem no2 : ¬ HasDGR 1 2 1 := fun h => Nat.not_succ_le_self 1 h.count_le
theorem gok2 : GOK [0] := ⟨no1, trivial⟩
theorem gok3 : GOK [1,0] := ⟨no2, gok2⟩
theorem no3 : ¬ HasDGR 1 3 3 := none_single gok3 (by decide +kernel)
theorem gok4 : GOK [3,1,0] := ⟨no3, gok3⟩
theorem no4 : ¬ HasDGR 1 4 6 := none_single gok4 (by decide +kernel)
theorem gok5 : GOK [6,3,1,0] := ⟨no4, gok4⟩
theorem no5 : ¬ HasDGR 1 5 11 := none_single gok5 (by decide +kernel)
theorem gok6 : GOK [11,6,3,1,0] := ⟨no5, gok5⟩
theorem no6 : ¬ HasDGR 1 6 17 := none_single gok6 (by decide +kernel)
theorem gok7 : GOK [17,11,6,3,1,0] := ⟨no6, gok6⟩
theorem no7 : ¬ HasDGR 1 7 25 := none_single gok7 (by decide +kernel)
theorem gok8 : GOK [25,17,11,6,3,1,0] := ⟨no7, gok7⟩
theorem no8 : ¬ HasDGR 1 8 34 := none_single gok8 (by decide +kernel)

end DisjointGolomb
