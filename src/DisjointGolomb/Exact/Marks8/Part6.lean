import DisjointGolomb.Exact.Marks8.Parts

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  Part 6 of the search for 5 disjoint rulers with 8 marks in `[1,43]`: first ruler 100..167 of the list.
-/

namespace DisjointGolomb

theorem b8_6 : lpG fin8 stop8 st8 D8_6 = true := by decide +kernel

end DisjointGolomb
