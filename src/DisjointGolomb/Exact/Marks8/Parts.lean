import DisjointGolomb.Exact.Marks8.Codes

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  The top level of the search for `(5, 8, 43)`, cut into parts.
-/

namespace DisjointGolomb

/-- The search from the second level on. -/
noncomputable def st8 : Ic → List Ic → Bool := stepG (noG 91952 (lastG T8 [9,18,26,32,37,40,42,43] 43) (3 + 1)) 378530 1
theorem st8_eq : st8 = stepG (noG 91952 (lastG T8 [9,18,26,32,37,40,42,43] 43) (3 + 1)) 378530 1 := rfl
def stop8 : Ic → Bool := fun s => Nat.ble (Nat.add 378530 1) (Nat.mul (3 + 2) s.c)
def fin8 : Bool := Nat.ble (Nat.add 378530 1) (Nat.mul (3 + 2) (Nat.add 91952 1))
noncomputable def D8_0 : List Ic := P8
theorem D8_0_eq : D8_0 = P8 := rfl
noncomputable def D8_1 : List Ic := dropG 10 D8_0
theorem D8_1_eq : D8_1 = dropG 10 D8_0 := rfl
noncomputable def D8_2 : List Ic := dropG 10 D8_1
theorem D8_2_eq : D8_2 = dropG 10 D8_1 := rfl
noncomputable def D8_3 : List Ic := dropG 12 D8_2
theorem D8_3_eq : D8_3 = dropG 12 D8_2 := rfl
noncomputable def D8_4 : List Ic := dropG 16 D8_3
theorem D8_4_eq : D8_4 = dropG 16 D8_3 := rfl
noncomputable def D8_5 : List Ic := dropG 22 D8_4
theorem D8_5_eq : D8_5 = dropG 22 D8_4 := rfl
noncomputable def D8_6 : List Ic := dropG 30 D8_5
theorem D8_6_eq : D8_6 = dropG 30 D8_5 := rfl

end DisjointGolomb
