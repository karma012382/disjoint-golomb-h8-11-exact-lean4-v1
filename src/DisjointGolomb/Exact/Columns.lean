import DisjointGolomb.Partitions.Marks1
import DisjointGolomb.Partitions.Marks2
import DisjointGolomb.Partitions.Marks3
import DisjointGolomb.Partitions.Marks4
import DisjointGolomb.Partitions.Marks5
import DisjointGolomb.Partitions.Marks6
import DisjointGolomb.Partitions.Marks7
import DisjointGolomb.Partitions.Marks8
import DisjointGolomb.Exact.Marks3
import DisjointGolomb.Exact.Marks4
import DisjointGolomb.Exact.Marks5
import DisjointGolomb.Exact.Marks6
import DisjointGolomb.Exact.Marks7
import DisjointGolomb.Exact.Marks8

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  The columns `J ≤ 8`: the exact value of `H(I, J)` for every `I ≥ 1`.  Both the families and the exclusions are
  checked by the kernel; these theorems have no hypotheses besides the range of `I`.
-/

namespace DisjointGolomb

/-- The whole column `J = 1`. -/
theorem column_1 : ∀ I, 1 ≤ I → IsH I 1 (I * 1) :=
  H_1_tail

/-- The whole column `J = 2`. -/
theorem column_2 : ∀ I, 1 ≤ I → IsH I 2 (I * 2) :=
  H_2_tail

/-- The whole column `J = 3`. -/
theorem column_3 : IsH 1 3 4 ∧ ∀ I, 2 ≤ I → IsH I 3 (I * 3) :=
  ⟨H_1_3, H_3_tail⟩

/-- The whole column `J = 4`. -/
theorem column_4 : IsH 1 4 7 ∧ IsH 2 4 9 ∧ ∀ I, 3 ≤ I → IsH I 4 (I * 4) :=
  ⟨H_1_4, H_2_4, H_4_tail⟩

/-- The whole column `J = 5`. -/
theorem column_5 : IsH 1 5 12 ∧ IsH 2 5 13 ∧ IsH 3 5 16 ∧ ∀ I, 4 ≤ I → IsH I 5 (I * 5) :=
  ⟨H_1_5, H_2_5, H_3_5, H_5_tail⟩

/-- The whole column `J = 6`. -/
theorem column_6 : IsH 1 6 18 ∧ IsH 2 6 19 ∧ IsH 3 6 21 ∧ ∀ I, 4 ≤ I → IsH I 6 (I * 6) :=
  ⟨H_1_6, H_2_6, H_3_6, H_6_tail⟩

/-- The whole column `J = 7`. -/
theorem column_7 : IsH 1 7 26 ∧ IsH 2 7 27 ∧ IsH 3 7 30 ∧ IsH 4 7 32 ∧ ∀ I, 5 ≤ I → IsH I 7 (I * 7) :=
  ⟨H_1_7, H_2_7, H_3_7, H_4_7, H_7_tail⟩

/-- The whole column `J = 8`. -/
theorem column_8 : IsH 1 8 35 ∧ IsH 2 8 37 ∧ IsH 3 8 38 ∧ IsH 4 8 41 ∧ IsH 5 8 44 ∧ ∀ I, 6 ≤ I → IsH I 8 (I * 8) :=
  ⟨H_1_8, H_2_8, H_3_8, H_4_8, H_5_8, H_8_tail⟩

end DisjointGolomb
