import DisjointGolomb.Exact.SingleRuler

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  `J = 3`: the exact value for `I = 1`.
-/

namespace DisjointGolomb

/-- An explicit family. -/
theorem has_1_3 : HasDGR 1 3 4 := chk_has [
  [1,2,4]] (by decide +kernel)

/-- `H(1, 3) = 4` -/
theorem H_1_3 : IsH 1 3 4 := IsH.of_gap has_1_3 no3

end DisjointGolomb
