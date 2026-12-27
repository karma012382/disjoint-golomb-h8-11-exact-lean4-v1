import DisjointGolomb.Search.WeightOrder

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  Tools for the tables: lower bounds for the length of a ruler (`GOK`), joining the parts of an enumeration, and exact
  values for small `I`.
-/

namespace DisjointGolomb

theorem eqL_ok : ∀ {a b : List Nat}, eqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    have h := cond_split h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_ok h.2]

theorem eqLL_ok : ∀ {a b : List (List Nat)}, eqLL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    have h := cond_split h
    rw [eqL_ok h.1, eqLL_ok h.2]

theorem cov_of {gs : List Nat} {M : Nat} {L : List (List Nat)} (hg : GOK gs)
    (h : eqLL (en (mp (fun g => M - g) gs) [1] 1 1) L = true) : Cov gs M L :=
  ⟨hg, fun _ ht => eqLL_ok h ▸ ht⟩

/-- There is no Golomb ruler with `J` marks in `[1,g]`. -/
theorem none_single {gs : List Nat} {g : Nat} (hg : GOK gs)
    (h : eqLL (en (mp (fun x => g - x) gs) [1] 1 1) [] = true) : ¬ HasDGR 1 (gs.length + 1) g :=
  none_of (cov_of hg h) 0 0 1 g (Nat.le_refl g) rfl

/-- The part whose second mark is `x`. -/
def slice (hs : List Nat) (x : Nat) : List (List Nat) :=
  onPos [] (fun D => en hs [x, 1] x D) (dadd x [1] 1)

theorem of_scan {f : Nat → Nat → List (List Nat)} {ms : List Nat} {last D : Nat} {T : List Nat} :
    ∀ n, T ∈ scan f ms last D n → ∃ y, last < y ∧ y ≤ n ∧ T ∈ onPos [] (f y) (dadd y ms D)
  | 0, h => nomatch h
  | n + 1, h => by
    have h' : T ∈ cond (Nat.ble (n + 1) last) []
      (onPos (scan f ms last D n) (fun D' => app (f (n + 1) D') (scan f ms last D n)) (dadd (n + 1) ms D)) := h
    match e : Nat.ble (n + 1) last with
    | true => rw [e] at h'; exact nomatch h'
    | false =>
      rw [e] at h'
      have hl : last < n + 1 := by
        match Nat.lt_or_ge last (n + 1) with
        | .inl a => exact a
        | .inr a => rw [Nat.ble_eq_true_of_le a] at e; exact nomatch e
      have rec1 : T ∈ scan f ms last D n → ∃ y, last < y ∧ y ≤ n + 1 ∧ T ∈ onPos [] (f y) (dadd y ms D) :=
        fun a => match of_scan n a with
          | ⟨y, p, q, r⟩ => ⟨y, p, Nat.le_succ_of_le q, r⟩
      have h2 : T ∈ onPos (scan f ms last D n) (fun D' => app (f (n + 1) D') (scan f ms last D n))
        (dadd (n + 1) ms D) := h'
      match e2 : dadd (n + 1) ms D with
      | 0 => rw [e2] at h2; exact rec1 h2
      | k + 1 =>
        rw [e2] at h2
        match mem_app h2 with
        | .inl a => exact ⟨n + 1, hl, Nat.le_refl _, by rw [e2]; exact a⟩
        | .inr a => exact rec1 a

/-- Join the checked parts. -/
theorem cov_slices {g : Nat} {gs : List Nat} {M : Nat} {L : List (List Nat)} (hg : GOK (g :: gs))
    (h : ∀ x, 1 < x → x ≤ M - g → ∀ t, t ∈ slice (mp (fun g => M - g) gs) x → t ∈ L) : Cov (g :: gs) M L :=
  ⟨hg, fun t ht => match of_scan (M - g) ht with
    | ⟨y, p, q, r⟩ => h y p q t r⟩

theorem rng_zero {P : Nat → Prop} {l : Nat} : ∀ x, l < x → x ≤ l → P x :=
  fun _ h h' => absurd (Nat.lt_of_lt_of_le h h') (Nat.lt_irrefl l)

theorem rng_step {P : Nat → Prop} {l n : Nat} (h : ∀ x, l < x → x ≤ n → P x) (hn : P (n + 1)) :
    ∀ x, l < x → x ≤ n + 1 → P x := fun x a b => match eq_or_ne x (n + 1) with
  | .inl e => e ▸ hn
  | .inr e => h x a (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne b e))

def cat : List (List (List Nat)) → List (List Nat)
  | [] => []
  | x :: l => app x (cat l)

theorem mem_cat {t : List Nat} {S : List (List Nat)} (h : t ∈ S) : ∀ {l : List (List (List Nat))}, S ∈ l → t ∈ cat l
  | _ :: _, .head _ => mem_app_l _ h
  | _ :: _, .tail _ a => mem_app_r _ (mem_cat h a)

end DisjointGolomb
