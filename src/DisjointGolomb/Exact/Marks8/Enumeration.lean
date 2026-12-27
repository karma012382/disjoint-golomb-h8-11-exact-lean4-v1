import DisjointGolomb.Exact.SingleRuler
import DisjointGolomb.Exact.Marks8.Rulers1
import DisjointGolomb.Exact.Marks8.Rulers2
import DisjointGolomb.Exact.Marks8.Rulers3
import DisjointGolomb.Exact.Marks8.Rulers4
import DisjointGolomb.Exact.Marks8.Rulers5

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 100000

/-!
  `J = 8`: joining the parts of the enumeration in `[1,43]`.
-/

namespace DisjointGolomb

noncomputable def lits_8 : List (List Nat) := cat [l8_2,l8_3,l8_4,l8_5,l8_6,l8_7,l8_8,l8_9,l8_10,l8_11,l8_12,l8_13,l8_14,l8_15,l8_16,l8_17,l8_18]

theorem in_8 {x : Nat} {S : List (List Nat)} (h : eqLL (slice [26,32,37,40,42,43] x) S = true)
    (hS : S ∈ [l8_2,l8_3,l8_4,l8_5,l8_6,l8_7,l8_8,l8_9,l8_10,l8_11,l8_12,l8_13,l8_14,l8_15,l8_16,l8_17,l8_18]) :
    ∀ t, t ∈ slice [26,32,37,40,42,43] x → t ∈ lits_8 := fun _ ht => mem_cat (eqLL_ok h ▸ ht) hS

theorem cov_8 : Cov [25,17,11,6,3,1,0] 43 lits_8 := cov_slices gok8 (
    rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_step (rng_zero (l := 1))
    (in_8 c8_2 (.head _)))
    (in_8 c8_3 (.tail _ (.head _))))
    (in_8 c8_4 (.tail _ (.tail _ (.head _)))))
    (in_8 c8_5 (.tail _ (.tail _ (.tail _ (.head _))))))
    (in_8 c8_6 (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (in_8 c8_7 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (in_8 c8_8 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (in_8 c8_9 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
    (in_8 c8_10 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
    (in_8 c8_11 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    (in_8 c8_12 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
    (in_8 c8_13 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (in_8 c8_14 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (in_8 c8_15 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (in_8 c8_16 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
    (in_8 c8_17 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))
    (in_8 c8_18 (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))

end DisjointGolomb
