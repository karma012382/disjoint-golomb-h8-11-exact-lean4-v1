import DisjointGolomb.Foundations.Naturals
import DisjointGolomb.Search.LastRuler

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  The search `noG` with prime codes: every mark `x` gets its own prime and a ruler is written as the product of the
  primes of its marks.  Disjointness is then a single greatest common divisor, which the kernel computes quickly.
-/

namespace DisjointGolomb

/-- The prime of the mark `x`: digit `x` of the large number `T` in base 256. -/
def pr (T x : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul 8 x)) 256

/-- The codes of `[1,N]` differ from 1 and are pairwise coprime. -/
def PR (T N : Nat) : Prop :=
  ∀ x, 1 ≤ x → x ≤ N → pr T x ≠ 1 ∧ ∀ y, 1 ≤ y → y ≤ N → x ≠ y → Nat.gcd (pr T x) (pr T y) = 1

def prod (T : Nat) : List Nat → Nat → Nat
  | [], Q => Q
  | x :: l, Q => prod T l (Nat.mul Q (pr T x))

/-! ### Coprime products -/

theorem one_of_mul {a b : Nat} (h : a * b = 1) : a = 1 := by
  match a, b, h with
  | 0, b, h => rw [Nat.zero_mul] at h; exact nomatch h
  | 1, _, _ => rfl
  | _ + 2, 0, h => exact nomatch h
  | a + 2, b + 1, h =>
    have : (a + 2) * (b + 1) = ((a + 2) * b + (a + 1)) + 1 := rfl
    rw [this] at h
    have h2 : (a + 2) * b + a + 1 = 0 := Nat.succ.inj h
    exact nomatch h2

theorem gcd_one_left (n : Nat) : Nat.gcd 1 n = 1 := by
  match (DisjointGolomb.gcd_dvd 1 n).1 with
  | ⟨c, h⟩ => exact one_of_mul h.symm

theorem cop_mul {a b c : Nat} (ha : Nat.gcd a c = 1) (hb : Nat.gcd b c = 1) : Nat.gcd (a * b) c = 1 := by
  have hd := DisjointGolomb.gcd_dvd (a * b) c
  have h1 : Nat.gcd (Nat.gcd (a * b) c) a = 1 := by
    have e := DisjointGolomb.gcd_dvd (Nat.gcd (a * b) c) a
    have h : Nat.gcd (Nat.gcd (a * b) c) a ∣ Nat.gcd a c := DisjointGolomb.dvd_gcd e.2 (DisjointGolomb.ndvd_trans e.1 hd.2)
    rw [ha] at h
    match h with
    | ⟨k, hk⟩ => exact one_of_mul hk.symm
  have h2 : Nat.gcd (a * b) c ∣ b := DisjointGolomb.coprime_dvd h1 hd.1
  have h3 : Nat.gcd (a * b) c ∣ Nat.gcd b c := DisjointGolomb.dvd_gcd h2 hd.2
  rw [hb] at h3
  match h3 with
  | ⟨k, hk⟩ => exact one_of_mul hk.symm

theorem cop_prod_l {T c : Nat} : ∀ (l : List Nat) (Q : Nat), Nat.gcd Q c = 1 → (∀ x, x ∈ l → Nat.gcd (pr T x) c = 1) →
    Nat.gcd (prod T l Q) c = 1
  | [], _, h, _ => h
  | x :: l, _, h, h2 => cop_prod_l l _ (cop_mul h (h2 x (.head _))) (fun y hy => h2 y (.tail _ hy))

theorem cop_prod_r {T c : Nat} (l : List Nat) (Q : Nat) (h : Nat.gcd c Q = 1) (h2 : ∀ x, x ∈ l → Nat.gcd c (pr T x) = 1) :
    Nat.gcd c (prod T l Q) = 1 := by
  rw [DisjointGolomb.gcd_comm]
  exact cop_prod_l l Q (by rw [DisjointGolomb.gcd_comm]; exact h) (fun x hx => by rw [DisjointGolomb.gcd_comm]; exact h2 x hx)

theorem dvd_prod_Q {T a : Nat} : ∀ (l : List Nat) (Q : Nat), a ∣ Q → a ∣ prod T l Q
  | [], _, h => h
  | x :: l, _, h => dvd_prod_Q l _ (DisjointGolomb.ndvd_trans h ⟨pr T x, rfl⟩)

theorem dvd_prod {T x : Nat} : ∀ (l : List Nat) (Q : Nat), x ∈ l → pr T x ∣ prod T l Q
  | _ :: l, Q, .head _ => dvd_prod_Q l _ ⟨Q, Nat.mul_comm _ _⟩
  | _ :: l, _, .tail _ h => dvd_prod l _ h

/-! ### The search -/

/-- A weight and a prime code. -/
structure Ic where
  c : Nat
  p : Nat

def cod (T : Nat) (s : It) : Ic := ⟨s.c, prod T s.m 1⟩

def filtG (Q : Nat) : List Ic → List Ic
  | [] => []
  | s :: L => cond (Nat.beq (Nat.gcd Q s.p) 1) (s :: filtG Q L) (filtG Q L)

def lpG (fin : Bool) (stop : Ic → Bool) (f : Ic → List Ic → Bool) : List Ic → Bool
  | [] => fin
  | s :: L => cond (stop s) true (cond (f s L) (lpG fin stop f L) false)

def lpGT (fin : Bool) (stop : Ic → Bool) (f : Ic → List Ic → Bool) : Nat → List Ic → Bool
  | 0, _ => true
  | _ + 1, [] => fin
  | n + 1, s :: L => cond (stop s) true (cond (f s L) (lpGT fin stop f n L) false)

def dropG : Nat → List Ic → List Ic
  | 0, L => L
  | _ + 1, [] => []
  | n + 1, _ :: L => dropG n L

theorem lpGT_join {fin : Bool} {stop : Ic → Bool} {f : Ic → List Ic → Bool} : ∀ (n : Nat) (L : List Ic),
    lpGT fin stop f n L = true → lpG fin stop f (dropG n L) = true → lpG fin stop f L = true
  | 0, _, _, h => h
  | _ + 1, [], h, _ => h
  | n + 1, s :: L, h, h2 => by
    have h' : cond (stop s) true (cond (f s L) (lpGT fin stop f n L) false) = true := h
    show cond (stop s) true (cond (f s L) (lpG fin stop f L) false) = true
    match e : stop s with
    | true => rfl
    | false =>
      rw [e] at h'
      have hs := cond_split h'
      show cond (f s L) (lpG fin stop f L) false = true
      rw [hs.1]; exact lpGT_join n L hs.2 h2

def stepG (g : Nat → Nat → List Ic → Bool) (d Q : Nat) (s : Ic) (L' : List Ic) : Bool :=
  onV (fun d' => onV (fun Q' => g d' Q' (filtG Q' L')) (Nat.mul Q s.p)) (Nat.sub d s.c)

def noG (cut : Nat) (last : Nat → Bool) : Nat → Nat → Nat → List Ic → Bool
  | 0, _, _, _ => false
  | 1, _, Q, _ => last Q
  | k + 2, d, Q, L => lpG (Nat.ble (Nat.add d 1) (Nat.mul (k + 2) (Nat.add cut 1)))
      (fun s => Nat.ble (Nat.add d 1) (Nat.mul (k + 2) s.c)) (stepG (noG cut last (k + 1)) d Q) L

theorem noG_two (cut : Nat) (last : Nat → Bool) (k d Q : Nat) (L : List Ic) : noG cut last (k + 2) d Q L =
    lpG (Nat.ble (Nat.add d 1) (Nat.mul (k + 2) (Nat.add cut 1)))
      (fun s => Nat.ble (Nat.add d 1) (Nat.mul (k + 2) s.c)) (stepG (noG cut last (k + 1)) d Q) L := rfl

def AscG : List Ic → Prop
  | [] => True
  | x :: L => (∀ y, y ∈ L → x.c ≤ y.c) ∧ AscG L

theorem ascG_filt {Q : Nat} : ∀ {L : List Ic}, AscG L → AscG (filtG Q L) ∧ ∀ y, y ∈ filtG Q L → y ∈ L
  | [], _ => ⟨trivial, fun _ h => h⟩
  | s :: L, h => by
    have ih := ascG_filt (Q := Q) h.2
    show AscG (cond (Nat.beq (Nat.gcd Q s.p) 1) _ _) ∧ ∀ y, y ∈ cond (Nat.beq (Nat.gcd Q s.p) 1) _ _ → _
    cases Nat.beq (Nat.gcd Q s.p) 1 with
    | true => exact ⟨⟨fun y hy => h.1 y (ih.2 y hy), ih.1⟩, fun y hy => match mem_cons_or hy with
        | .inl e => e ▸ .head _
        | .inr e => .tail _ (ih.2 y e)⟩
    | false => exact ⟨ih.1, fun y hy => .tail _ (ih.2 y hy)⟩

theorem mem_filtG {Q : Nat} {t : Ic} (h : Nat.gcd Q t.p = 1) : ∀ {L : List Ic}, t ∈ L → t ∈ filtG Q L
  | _ :: _, .head _ => by
    show t ∈ cond (Nat.beq (Nat.gcd Q t.p) 1) _ _
    rw [h]; exact .head _
  | s :: L, .tail _ ht => by
    show t ∈ cond (Nat.beq (Nat.gcd Q s.p) 1) _ _
    have := mem_filtG h ht
    cases Nat.beq (Nat.gcd Q s.p) 1 with
    | true => exact .tail _ this
    | false => exact this

theorem ic_eq_or : ∀ r s : Ic, r = s ∨ r ≠ s
  | ⟨c, p⟩, ⟨c', p'⟩ => match eq_or_ne c c', eq_or_ne p p' with
    | .inl a, .inl b => .inl (by rw [a, b])
    | .inr a, _ => .inr (fun e => a (congrArg Ic.c e))
    | .inl _, .inr b => .inr (fun e => b (congrArg Ic.p e))

theorem find_cod (T : Nat) (s : Ic) : ∀ X : List It, (∃ t, t ∈ X ∧ cod T t = s) ∨ ∀ t, t ∈ X → cod T t ≠ s
  | [] => .inr (fun _ h => nomatch h)
  | t :: X => match ic_eq_or (cod T t) s with
    | .inl e => .inl ⟨t, .head _, e⟩
    | .inr e => match find_cod T s X with
      | .inl ⟨u, hu, a⟩ => .inl ⟨u, .tail _ hu, a⟩
      | .inr h => .inr (fun u hu => match mem_cons_or hu with
        | .inl a => a ▸ e
        | .inr a => h u a)

structure Fam3 (T J N cut k d Q : Nat) (L : List Ic) (X : List It) : Prop where
  len : X.length = k
  mem : ∀ t, t ∈ X → cod T t ∈ L ∨ cut + 1 ≤ t.c
  pw : PW X
  gol : ∀ t, t ∈ X → Gol J N t.m
  free : ∀ t, t ∈ X → ∀ x, x ∈ t.m → Nat.gcd Q (pr T x) = 1
  sum : csum X ≤ d

theorem lpG_sound {T J N cut k d Q : Nat} (hPR : PR T N) (hJ : 0 < J) {g : Nat → Nat → List Ic → Bool}
    (hg : ∀ d Q L, g d Q L = true → AscG L → (∀ y, y ∈ L → y.c ≤ cut + 1) → ∀ X, Fam3 T J N cut k d Q L X → False) :
    ∀ L, lpG (Nat.ble (d + 1) ((k + 1) * (cut + 1))) (fun s => Nat.ble (d + 1) ((k + 1) * s.c)) (stepG g d Q) L = true →
      AscG L → (∀ y, y ∈ L → y.c ≤ cut + 1) → ∀ X, Fam3 T J N cut (k + 1) d Q L X → False
  | [], hl, _, _, X, h => by
    have h1 : d + 1 ≤ (k + 1) * (cut + 1) := Nat.le_of_ble_eq_true hl
    have h2 : X.length * (cut + 1) ≤ csum X := csum_ge (fun t ht => match h.mem t ht with
      | .inl a => nomatch a
      | .inr a => a)
    rw [h.len] at h2
    exact Nat.not_succ_le_self d (Nat.le_trans h1 (Nat.le_trans h2 h.sum))
  | s :: L, hl, ha, hc, X, h => by
    have hl' : cond (Nat.ble (d + 1) ((k + 1) * s.c)) true
      (cond (stepG g d Q s L) (lpG (Nat.ble (d + 1) ((k + 1) * (cut + 1)))
        (fun s => Nat.ble (d + 1) ((k + 1) * s.c)) (stepG g d Q) L) false) = true := hl
    match e : Nat.ble (d + 1) ((k + 1) * s.c) with
    | true =>
      have h1 : d + 1 ≤ (k + 1) * s.c := Nat.le_of_ble_eq_true e
      have h2 : X.length * s.c ≤ csum X := csum_ge (fun t ht => match h.mem t ht with
        | .inr a => Nat.le_trans (hc s (.head _)) a
        | .inl a => match mem_cons_or a with
          | .inl a => Nat.le_of_eq (congrArg Ic.c a.symm)
          | .inr a => ha.1 _ a)
      rw [h.len] at h2
      exact Nat.not_succ_le_self d (Nat.le_trans h1 (Nat.le_trans h2 h.sum))
    | false =>
      rw [e] at hl'
      have hl2 := cond_split hl'
      match find_cod T s X with
      | .inl ⟨r, hr, er⟩ =>
          obtain ⟨X', p, q, u, v⟩ := take_out hr h.pw
          have ec : s.c = r.c := congrArg Ic.c er.symm
          have ep : s.p = prod T r.m 1 := congrArg Ic.p er.symm
          have hs := h.sum
          rw [v] at hs
          have gr := h.gol r hr
          have hcop : ∀ t, t ∈ X' → ∀ x, x ∈ t.m → Nat.gcd s.p (pr T x) = 1 := fun t ht x hx => by
            have gt := h.gol t (u t ht).1
            rw [ep]
            refine cop_prod_l r.m 1 (gcd_one_left _) (fun y hy => ?_)
            exact (hPR y (gr.lo y hy) (gr.up y hy)).2 x (gt.lo x hx) (gt.up x hx)
              (fun e => (u t ht).2 y hy (e ▸ hx))
          have hfree : ∀ t, t ∈ X' → ∀ x, x ∈ t.m → Nat.gcd (Q * s.p) (pr T x) = 1 := fun t ht x hx =>
            cop_mul (h.free t (u t ht).1 x hx) (hcop t ht x hx)
          have hgo : g (d - s.c) (Q * s.p) (filtG (Q * s.p) L) = true := by
            have h2 : onV (fun d' => onV (fun Q' => g d' Q' (filtG Q' L)) (Nat.mul Q s.p)) (Nat.sub d s.c) = true := hl2.1
            rw [onV_eq, onV_eq] at h2; exact h2
          have hf := ascG_filt (Q := Q * s.p) ha.2
          refine hg _ _ _ hgo hf.1 (fun y hy => hc y (.tail _ (hf.2 y hy))) X' ⟨Nat.succ.inj (p.trans h.len),
            fun t ht => ?_, q, fun t ht => h.gol t (u t ht).1, hfree, ?_⟩
          · match h.mem t (u t ht).1 with
            | .inr b => exact .inr b
            | .inl b =>
              refine .inl (mem_filtG (cop_prod_r t.m 1 (by rw [DisjointGolomb.gcd_comm]; exact gcd_one_left _) (hfree t ht)) ?_)
              match mem_cons_or b with
              | .inr b => exact b
              | .inl b =>
                have gt := h.gol t (u t ht).1
                match hm : t.m with
                | [] => have hn := gt.len; rw [hm] at hn; exact absurd hJ (by rw [← hn]; exact Nat.lt_irrefl 0)
                | x :: l =>
                  have hx : x ∈ t.m := by rw [hm]; exact .head _
                  have h1 := hcop t ht x hx
                  have h2 : pr T x ∣ s.p := by rw [← b]; exact dvd_prod t.m 1 hx
                  have h3 : pr T x ∣ Nat.gcd s.p (pr T x) := DisjointGolomb.dvd_gcd h2 (DisjointGolomb.ndvd_refl _)
                  rw [h1] at h3
                  match h3 with
                  | ⟨_, hk⟩ =>
                    have h4 := one_of_mul hk.symm
                    exact absurd h4 (hPR x (gt.lo x hx) (gt.up x hx)).1
          · have : csum X' + s.c ≤ (d - s.c) + s.c := by
              rw [ec, nsub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hs), Nat.add_comm]; exact hs
            exact DisjointGolomb.le_of_add_le_add_right _ this
      | .inr a => exact lpG_sound hPR hJ hg L hl2.2 ha.2 (fun y hy => hc y (.tail _ hy)) X ⟨h.len, fun t ht =>
          (match h.mem t ht with
          | .inr b => .inr b
          | .inl b => match mem_cons_or b with
            | .inl b => absurd b (a t ht)
            | .inr b => .inl b), h.pw, h.gol, h.free, h.sum⟩

theorem noG_sound {T J N cut : Nat} (hPR : PR T N) (hJ : 0 < J) {last : Nat → Bool}
    (hlast : ∀ Q, last Q = true → ∀ r, Gol J N r → (∀ x, x ∈ r → Nat.gcd Q (pr T x) = 1) → False) :
    ∀ (k d Q : Nat) (L : List Ic), noG cut last k d Q L = true → AscG L → (∀ y, y ∈ L → y.c ≤ cut + 1) →
      ∀ X, Fam3 T J N cut k d Q L X → False
  | 0, _, _, _, h => nomatch h
  | 1, _, Q, _, h => fun _ _ X hX => match X, hX with
    | [], hX => nomatch hX.len
    | t :: _, hX => hlast Q h t.m (hX.gol t (.head _)) (hX.free t (.head _))
  | k + 2, _, _, L, h => lpG_sound hPR hJ (fun d Q L => noG_sound hPR hJ hlast (k + 1) d Q L) L h

/-! ### The last ruler and the table of primes -/

def lenA : List Nat → Nat → Nat
  | [], n => n
  | _ :: l, n => lenA l (Nat.add n 1)

theorem lenA_eq : ∀ (l : List Nat) (n : Nat), lenA l n = l.length + n
  | [], n => (Nat.zero_add n).symm
  | _ :: l, n => (lenA_eq l (n + 1)).trans (Nat.succ_add_eq_add_succ _ _).symm

theorem len_eq (l : List Nat) : lenA l 0 = l.length := lenA_eq l 0

/-- The remaining marks do not contain a Golomb ruler. -/
def lastG (T : Nat) (hs : List Nat) (N Q : Nat) : Bool :=
  (fun av => onV (dfs hs av [] 1) (Nat.sub (lenA av 0) (lenA hs 0))) (pick (fun x => Nat.beq (Nat.gcd Q (pr T x)) 1) N [])

theorem sub_bound (a b : Nat) : a ≤ b + (a - b) := by
  match Nat.lt_or_ge a b with
  | .inl h => exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_right _ _)
  | .inr h => exact Nat.le_of_eq (nadd_sub_of_le h).symm

theorem lastG_sound {T : Nat} {gs : List Nat} {N Q : Nat} (hg : GOK gs)
    (h : lastG T (mp (fun g => N - g) gs) N Q = true)
    {r : List Nat} (hr : Gol gs.length N r) (hU : ∀ x, x ∈ r → Nat.gcd Q (pr T x) = 1) : False := by
  match sorted_of hr.dis hr.lo hr.up with
  | ⟨s, hi, hs, e⟩ =>
    have h' : onV (dfs (mp (fun g => N - g) gs) (pick (fun x => Nat.beq (Nat.gcd Q (pr T x)) 1) N []) [] 1)
      (Nat.sub (lenA (pick (fun x => Nat.beq (Nat.gcd Q (pr T x)) 1) N []) 0) (lenA (mp (fun g => N - g) gs) 0)) = true := h
    rw [onV_eq, len_eq, len_eq] at h'
    refine dfs_sound _ _ s [] 0 1 _ h' (sub_bound _ _) (inc_pick N [] trivial) hi (fun y hy => ?_)
      (up_of gs s 0 hg hi (fun y hy => hr.up y (hs y hy)) (hr.sid.sub hs) (e.trans hr.len)) (.inr ⟨rfl, rfl⟩)
      (hr.sid.sub (fun x hx => match mem_rv s hx with
        | .inl a => hs x a
        | .inr a => nomatch a)) trivial (fun _ a => nomatch a)
    refine pick_mem ?_ (hr.lo y (hs y hy)) N (hr.up y (hs y hy))
    show Nat.beq (Nat.gcd Q (pr T y)) 1 = true
    rw [hU y (hs y hy)]; rfl

def rowPR (T x : Nat) : Nat → Bool
  | 0 => true
  | y + 1 => cond (cond (Nat.beq x (y + 1)) true (Nat.beq (Nat.gcd (pr T x) (pr T (y + 1))) 1)) (rowPR T x y) false

def chkPR (T N : Nat) : Nat → Bool
  | 0 => true
  | x + 1 => cond (neB (pr T (x + 1)) 1) (cond (rowPR T (x + 1) N) (chkPR T N x) false) false

theorem rowPR_ok {T x : Nat} : ∀ {n : Nat}, rowPR T x n = true → ∀ y, 1 ≤ y → y ≤ n → x ≠ y →
    Nat.gcd (pr T x) (pr T y) = 1
  | 0, _, y, h1, h2, _ => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_self 0)
  | n + 1, h, y, h1, h2, hne => by
    have h := cond_split h
    match eq_or_ne y (n + 1) with
    | .inr e => exact rowPR_ok h.2 y h1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 e)) hne
    | .inl e =>
      have h3 : cond (Nat.beq x (n + 1)) true (Nat.beq (Nat.gcd (pr T x) (pr T (n + 1))) 1) = true := h.1
      rw [beq_ne (e ▸ hne)] at h3
      rw [e]; exact Nat.eq_of_beq_eq_true h3

theorem chkPR_ok {T N : Nat} : ∀ {n : Nat}, chkPR T N n = true → ∀ x, 1 ≤ x → x ≤ n → pr T x ≠ 1 ∧
    ∀ y, 1 ≤ y → y ≤ N → x ≠ y → Nat.gcd (pr T x) (pr T y) = 1
  | 0, _, x, h1, h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_self 0)
  | n + 1, h, x, h1, h2 => by
    have h := cond_split h
    have h' := cond_split h.2
    match eq_or_ne x (n + 1) with
    | .inr e => exact chkPR_ok h'.2 x h1 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 e))
    | .inl e => rw [e]; exact ⟨neB_ne h.1, rowPR_ok h'.1⟩

def eqC (a b : Ic) : Bool := cond (Nat.beq a.c b.c) (Nat.beq a.p b.p) false

def eqCL : List Ic → List Ic → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: a, y :: b => cond (eqC x y) (eqCL a b) false

theorem eqCL_ok : ∀ {a b : List Ic}, eqCL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | ⟨c, m⟩ :: a, ⟨c', m'⟩ :: b, h => by
    have h := cond_split h
    have h1 := cond_split h.1
    have e1 : c = c' := Nat.eq_of_beq_eq_true h1.1
    have e2 : m = m' := Nat.eq_of_beq_eq_true h1.2
    rw [e1, e2, eqCL_ok h.2]

def leAllC (c : Nat) (L : List Ic) : Bool := allB (fun y => Nat.ble y.c c) L

theorem asc_cod {T : Nat} : ∀ {L : List It}, Asc L → AscG (mp (cod T) L)
  | [], _ => trivial
  | _ :: _, h => ⟨fun _ hy => match mem_mp hy with
      | ⟨t, ht, e⟩ => e ▸ h.1 t ht, asc_cod h.2⟩

/-- **Lower bound theorem for larger cells, with prime codes.** `P` is the sorted list of codes of the rulers of weight at most `cut`. -/
theorem none_big {g g' : Nat} {gs : List Nat} {M : Nat} {L : List (List Nat)} (hL : Cov (g :: gs) M L)
    (hg : ¬ HasDGR 1 (gs.length + 2) g') (T W n I N cut : Nat) (P : List Ic) (hN : N ≤ M)
    (hT : chkPR T N N = true)
    (hP : eqCL (mp (cod T) (msort n (cutI cut (items W N L)))) P = true) (hc : leAllC (cut + 1) P = true)
    (h : noG cut (lastG T (mp (fun x => N - x) (g' :: g :: gs)) N) I (tot W N) 1 P = true) :
    ¬ HasDGR I (gs.length + 2) N := by
  intro ⟨R, hR⟩
  match golS (W := W) hL hN R (dgr_gol hR) hR.disj with
  | ⟨X, h1, h2, h3⟩ =>
    have hs := msort_ok n (cutI cut (items W N L))
    have ha := asc_cod (T := T) hs.1
    have hm : ∀ t, t ∈ msort n (cutI cut (items W N L)) → cod T t ∈ P := fun t ht => by
      rw [← eqCL_ok hP]; exact mem_mp_of ht
    rw [eqCL_ok hP] at ha
    refine noG_sound (J := gs.length + 2) (N := N) (chkPR_ok hT) (Nat.succ_pos _)
      (fun U hU r hr hf => lastG_sound (gs := g' :: g :: gs) ⟨hg, hL.1⟩ hU hr hf) I _ 1 P h ha
      (fun y hy => Nat.le_of_ble_eq_true (allB_mem hc y hy)) X
      ⟨h1.trans hR.count, fun t ht => (mem_cutI (cut := cut) (h3 t ht).1).imp (fun a => hm t (hs.2 t a)) id, h2,
        fun t ht => (h3 t ht).2.2.1, fun _ _ _ _ => gcd_one_left _, ?_⟩
    rw [csum_flat (fun t ht => (h3 t ht).2.1)]
    have key : ∀ x, x ∈ flat (mp It.m X) → ∃ r, r ∈ R ∧ x ∈ r := fun x hx => match mem_flat hx with
      | ⟨m, hm, a⟩ => match mem_mp hm with
        | ⟨t, ht, e⟩ => match (h3 t ht).2.2.2 with
          | ⟨r, hr, q⟩ => ⟨r, hr, q x (e ▸ a)⟩
    refine wsum_le W N _ (distinct_flat (fun m hm => ?_) (pd_items h2)) (fun x hx => ?_) (fun x hx => ?_)
    · match mem_mp hm with
      | ⟨t, ht, e⟩ => rw [e]; exact (h3 t ht).2.2.1.dis
    · match key x hx with
      | ⟨r, hr, q⟩ => exact hR.lower r hr x q
    · match key x hx with
      | ⟨r, hr, q⟩ => exact hR.upper r hr x q

end DisjointGolomb
