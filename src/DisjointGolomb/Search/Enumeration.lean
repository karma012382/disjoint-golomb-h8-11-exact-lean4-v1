import DisjointGolomb.Search.Definitions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  Completeness of the enumeration `en`: every Golomb ruler with `J` marks in `[1,N]` is a translate of a listed one.
-/

namespace DisjointGolomb

theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  match e : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_gt h)

theorem Sidon.sub {r s : List Nat} (h : Sidon s) (hs : ∀ x, x ∈ r → x ∈ s) : Sidon r :=
  fun a ha b hb c hc d hd e => h a (hs a ha) b (hs b hb) c (hs c hc) d (hs d hd) e

/-! ### Difference sets -/

/-- A set bit of `D` is `0` or a difference of two marks of `ms`. -/
def InvD (ms : List Nat) (D : Nat) : Prop :=
  0 < D ∧ ∀ e, bit D e = true → e = 0 ∨ ∃ c, c ∈ ms ∧ ∃ d, d ∈ ms ∧ c = d + e

theorem InvD.start : InvD [1] 1 := ⟨Nat.succ_pos 0, fun e h => match e with
  | 0 => .inl rfl
  | e + 1 => by
    rw [bit_succ, show (1 / 2) = 0 from rfl, bit_zero] at h
    exact nomatch h⟩

theorem dadd_ok {x : Nat} {M : List Nat} (hS : Sidon (x :: M)) (hx : ∀ m, m ∈ M → m < x) :
    ∀ (ms : List Nat) (D : Nat), Distinct ms → (∀ m, m ∈ ms → m ∈ M) → 0 < D →
    (∀ e, bit D e = true → e = 0 ∨ (∃ c, c ∈ M ∧ ∃ d, d ∈ M ∧ c = d + e) ∨
      ∃ m, m ∈ M ∧ ¬ (m ∈ ms) ∧ x = m + e) →
    InvD (x :: M) (dadd x ms D)
  | [], D, _, _, h0, h => ⟨h0, fun e he => match h e he with
      | .inl a => .inl a
      | .inr (.inl ⟨c, hc, d, hd, a⟩) => .inr ⟨c, .tail _ hc, d, .tail _ hd, a⟩
      | .inr (.inr ⟨m, hm, _, a⟩) => .inr ⟨x, .head _, m, .tail _ hm, a⟩⟩
  | m :: ms, D, hd, hM, h0, h => by
    have hmx := hx m (hM m (.head _))
    have ex : m + (x - m) = x := nadd_sub_of_le (Nat.le_of_lt hmx)
    show InvD (x :: M) (cond (bit D (x - m)) 0 (dadd x ms (D + 2 ^ (x - m))))
    match hb : bit D (x - m) with
    | true =>
      refine absurd (h _ hb) ?_
      intro h'
      match h' with
      | .inl a => rw [a] at ex; exact Nat.lt_irrefl m (Nat.lt_of_lt_of_eq hmx ex.symm)
      | .inr (.inl ⟨c, hc, d, hd', a⟩) =>
        have e2 : x + d = c + m := by rw [a, Nat.add_assoc, Nat.add_comm (x - m) m, ex, Nat.add_comm]
        match hS x (.head _) d (.tail _ hd') c (.tail _ hc) m (.tail _ (hM m (.head _))) e2 with
        | .inl b => exact Nat.lt_irrefl c (Nat.lt_of_lt_of_eq (hx c hc) b.1)
        | .inr b => exact Nat.lt_irrefl m (Nat.lt_of_lt_of_eq hmx b.1)
      | .inr (.inr ⟨m', _, hm', a⟩) =>
        have : m = m' := nadd_right_cancel (ex.trans a)
        exact hm' (this ▸ .head _)
    | false =>
      refine dadd_ok hS hx ms _ hd.2 (fun y hy => hM y (.tail _ hy)) (Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _)) ?_
      intro e he
      match bit_add (x - m) e D hb he with
      | .inl a => exact .inr (.inr ⟨m, hM m (.head _), hd.1, by rw [a]; exact ex.symm⟩)
      | .inr a => match h e a with
        | .inl b => exact .inl b
        | .inr (.inl b) => exact .inr (.inl b)
        | .inr (.inr ⟨m', p, q, s⟩) => exact .inr (.inr ⟨m', p, fun b => q (.tail _ b), s⟩)

/-! ### One step -/

theorem onPos_pos {α : Type} {z : α} {f : Nat → α} : ∀ {n : Nat}, 0 < n → onPos z f n = f n
  | _ + 1, _ => rfl

theorem mem_scan {f : Nat → Nat → List (List Nat)} {ms : List Nat} {last D y : Nat} {T : List Nat}
    (hl : last < y) (hD : 0 < dadd y ms D) (hT : T ∈ f y (dadd y ms D)) :
    ∀ n, y ≤ n → T ∈ scan f ms last D n
  | 0, h => absurd (Nat.lt_of_lt_of_le hl h) (Nat.not_lt_zero _)
  | n + 1, h => by
    show T ∈ cond (Nat.ble (n + 1) last) [] _
    rw [ble_false (Nat.lt_of_lt_of_le hl h)]
    show T ∈ onPos (scan f ms last D n) (fun D' => app (f (n + 1) D') (scan f ms last D n)) (dadd (n + 1) ms D)
    match eq_or_ne y (n + 1) with
    | .inl e => rw [← e, onPos_pos hD]; exact mem_app_l _ hT
    | .inr e =>
      have ih := mem_scan hl hD hT n (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e))
      match dadd (n + 1) ms D with
      | 0 => exact ih
      | _ + 1 => exact mem_app_r _ ih

/-! ### Increasing lists -/

/-- `last < y₁ < y₂ < …` -/
def Inc (last : Nat) : List Nat → Prop
  | [] => True
  | y :: ys => last < y ∧ Inc y ys

theorem Inc.lt : ∀ {ys : List Nat} {l : Nat}, Inc l ys → ∀ y, y ∈ ys → l < y
  | _ :: _, _, h, _, .head _ => h.1
  | _ :: _, _, h, _, .tail _ hy => Nat.lt_trans h.1 (Inc.lt h.2 _ hy)

theorem Inc.distinct : ∀ {ys : List Nat} {l : Nat}, Inc l ys → Distinct ys
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨fun a => Nat.lt_irrefl _ (h.2.lt _ a), h.2.distinct⟩

theorem Inc.weak {l l' : Nat} (hl : l' ≤ l) : ∀ {ys : List Nat}, Inc l ys → Inc l' ys
  | [], _ => trivial
  | _ :: _, h => ⟨Nat.lt_of_le_of_lt hl h.1, h.2⟩

/-- Put the entries of `ys` in front, one after the other. -/
def rv : List Nat → List Nat → List Nat
  | [], ms => ms
  | y :: ys, ms => rv ys (y :: ms)

theorem mem_rv_r {x : Nat} : ∀ (ys : List Nat) {ms : List Nat}, x ∈ ms → x ∈ rv ys ms
  | [], _, h => h
  | _ :: ys, _, h => mem_rv_r ys (.tail _ h)

theorem mem_rv {x : Nat} : ∀ (ys : List Nat) {ms : List Nat}, x ∈ rv ys ms → x ∈ ys ∨ x ∈ ms
  | [], _, h => .inr h
  | _ :: ys, _, h => match mem_rv ys h with
    | .inl a => .inl (.tail _ a)
    | .inr a => match mem_hd a with
      | .inl b => .inl (b ▸ .head _)
      | .inr b => .inr b

theorem distinct_rv : ∀ {ys : List Nat} {l : Nat} {ms : List Nat}, Inc l ys → Distinct ms →
    (∀ m, m ∈ ms → m ≤ l) → Distinct (rv ys ms)
  | [], _, _, _, h, _ => h
  | y :: _, _, ms, h, hd, hm => distinct_rv (ms := y :: ms) h.2
      ⟨fun a => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h.1 (hm y a)), hd⟩
      (fun m a => match mem_hd a with
        | .inl b => Nat.le_of_eq b
        | .inr b => Nat.le_trans (hm m b) (Nat.le_of_lt h.1))

theorem len_rv : ∀ (ys ms : List Nat), (rv ys ms).length = ys.length + ms.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: ys, ms => (len_rv ys (_ :: ms)).trans (Nat.succ_add_eq_add_succ _ _).symm

/-- Every mark is at most its upper limit. -/
def UpH : List Nat → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | h :: hs, y :: ys => y ≤ h ∧ UpH hs ys

theorem en_complete : ∀ (hs ys ms : List Nat) (last D : Nat), InvD ms D → Inc last ys → UpH hs ys →
    Sidon (rv ys ms) → Distinct ms → (∀ m, m ∈ ms → m ≤ last) → rv ys ms ∈ en hs ms last D
  | [], [], _, _, _, _, _, _, _, _, _ => .head _
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => h.elim
  | h :: hs, y :: ys, ms, last, D, hI, hi, hu, hS, hd, hm => by
    have hlt : ∀ m, m ∈ ms → m < y := fun m a => Nat.lt_of_le_of_lt (hm m a) hi.1
    have hS' : Sidon (y :: ms) := Sidon.sub (show Sidon (rv ys (y :: ms)) from hS) (fun x hx => mem_rv_r ys hx)
    have hI' : InvD (y :: ms) (dadd y ms D) := dadd_ok hS' hlt ms D hd (fun _ a => a) hI.1
      (fun e he => (hI.2 e he).imp id .inl)
    have hd' : Distinct (y :: ms) := ⟨fun a => Nat.lt_irrefl _ (hlt y a), hd⟩
    exact mem_scan (f := fun x D' => en hs (x :: ms) x D') hi.1 hI'.1
      (en_complete hs ys (y :: ms) y _ hI' hi.2 hu.2 hS hd' (fun m a => match mem_hd a with
        | .inl b => Nat.le_of_eq b
        | .inr b => Nat.le_of_lt (hlt m b))) h hu.1

/-! ### A ruler as an increasing list with first mark 1 -/

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  match e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem neB_of {a b : Nat} (h : a ≠ b) : neB a b = true := by
  unfold neB; rw [beq_ne h]; rfl

theorem allB_of {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x, x ∈ l → p x = true) → allB p l = true
  | [], _ => rfl
  | x :: _, h => by
    show cond (p x) _ false = true
    rw [h x (.head _)]; exact allB_of (fun y hy => h y (.tail _ hy))

def memB (r : List Nat) (x : Nat) : Bool := cond (allB (fun y => neB x y) r) false true

theorem memB_of {r : List Nat} {x : Nat} (h : x ∈ r) : memB r x = true := by
  unfold memB
  match e : allB (fun y => neB x y) r with
  | false => rfl
  | true => exact absurd rfl (neB_ne (allB_mem e x h))

theorem of_memB {r : List Nat} {x : Nat} (h : memB r x = true) : x ∈ r := by
  match mem_or x r with
  | .inl a => exact a
  | .inr a =>
    have e : allB (fun y => neB x y) r = true := allB_of (fun y hy => neB_of (fun e => a (by rw [e]; exact hy)))
    unfold memB at h
    rw [e] at h
    exact nomatch h

/-- Put the marks of `[1,n]` that lie in `S` in front of `acc`. -/
def pick (S : Nat → Bool) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => cond (S (n + 1)) (pick S n ((n + 1) :: acc)) (pick S n acc)

theorem inc_pick {S : Nat → Bool} : ∀ (n : Nat) (acc : List Nat), Inc n acc → Inc 0 (pick S n acc)
  | 0, _, h => h
  | n + 1, acc, h => by
    show Inc 0 (cond (S (n + 1)) _ _)
    cases S (n + 1) with
    | true => exact inc_pick n _ ⟨Nat.lt_succ_self n, h⟩
    | false => exact inc_pick n _ (h.weak (Nat.le_succ n))

theorem pick_acc {S : Nat → Bool} {x : Nat} : ∀ (n : Nat) {acc : List Nat}, x ∈ acc → x ∈ pick S n acc
  | 0, _, h => h
  | n + 1, acc, h => by
    show x ∈ cond (S (n + 1)) _ _
    cases S (n + 1) with
    | true => exact pick_acc n (.tail _ h)
    | false => exact pick_acc n h

theorem mem_pick {S : Nat → Bool} {x : Nat} : ∀ (n : Nat) {acc : List Nat}, x ∈ pick S n acc →
    x ∈ acc ∨ S x = true
  | 0, _, h => .inl h
  | n + 1, acc, h => by
    have h' : x ∈ cond (S (n + 1)) (pick S n ((n + 1) :: acc)) (pick S n acc) := h
    match e : S (n + 1) with
    | true =>
      rw [e] at h'
      match mem_pick n h' with
      | .inl a => match mem_hd a with
        | .inl b => exact .inr (b ▸ e)
        | .inr b => exact .inl b
      | .inr a => exact .inr a
    | false => rw [e] at h'; exact mem_pick n h'

theorem pick_mem {S : Nat → Bool} {x : Nat} (hx : S x = true) (h1 : 1 ≤ x) : ∀ (n : Nat) {acc : List Nat},
    x ≤ n → x ∈ pick S n acc
  | 0, _, h => absurd (Nat.le_trans h1 h) (Nat.not_succ_le_self 0)
  | n + 1, acc, h => by
    show x ∈ cond (S (n + 1)) _ _
    match eq_or_ne x (n + 1) with
    | .inl e => rw [← e, hx]; exact pick_acc n (.head _)
    | .inr e =>
      have h2 : x ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h e)
      cases S (n + 1) with
      | true => exact pick_mem hx h1 n h2
      | false => exact pick_mem hx h1 n h2

theorem mem_del_of {x y : Nat} : ∀ {s : List Nat}, y ∈ s → y ≠ x → y ∈ del x s
  | z :: s, h, e => by
    unfold del
    match Nat.decEq z x with
    | .isTrue a => match mem_hd h with
      | .inl b => exact absurd (b.trans a) e
      | .inr b => exact b
    | .isFalse _ => match mem_hd h with
      | .inl b => exact b ▸ .head _
      | .inr b => exact .tail _ (mem_del_of b e)

theorem len_del_mem {x : Nat} : ∀ {s : List Nat}, x ∈ s → (del x s).length + 1 ≤ s.length
  | z :: s, h => by
    unfold del
    match Nat.decEq z x with
    | .isTrue _ => exact Nat.le_refl _
    | .isFalse a => match mem_hd h with
      | .inl b => exact absurd b.symm a
      | .inr b => exact Nat.succ_le_succ (len_del_mem b)

theorem len_sub : ∀ (r s : List Nat), Distinct r → (∀ x, x ∈ r → x ∈ s) → r.length ≤ s.length
  | [], _, _, _ => Nat.zero_le _
  | x :: r, s, ⟨h1, h2⟩, h => by
    have : r.length ≤ (del x s).length := len_sub r (del x s) h2 (fun y hy =>
      mem_del_of (h y (.tail _ hy)) (fun e => h1 (e ▸ hy)))
    exact Nat.le_trans (Nat.succ_le_succ this) (len_del_mem (h x (.head _)))

theorem sorted_of {N : Nat} {r : List Nat} (hd : Distinct r) (h1 : ∀ x, x ∈ r → 1 ≤ x) (h2 : ∀ x, x ∈ r → x ≤ N) :
    ∃ s, Inc 0 s ∧ (∀ x, x ∈ s → x ∈ r) ∧ s.length = r.length := by
  have hi := inc_pick (S := memB r) N [] trivial
  have hs : ∀ x, x ∈ pick (memB r) N [] → x ∈ r := fun x hx => match mem_pick N hx with
    | .inl a => nomatch a
    | .inr a => of_memB a
  exact ⟨_, hi, hs, Nat.le_antisymm (len_sub _ _ hi.distinct hs)
    (len_sub _ _ hd (fun x hx => pick_mem (memB_of hx) (h1 x hx) N (h2 x hx)))⟩

theorem Inc.unshift {a : Nat} : ∀ {ys : List Nat} {l : Nat}, Inc (l + a) ys →
    ∃ zs, Inc l zs ∧ ys = mp (fun z => z + a) zs
  | [], _, _ => ⟨[], trivial, rfl⟩
  | y :: ys, l, h => by
    have hy : y - a + a = y := nsub_add_cancel (Nat.le_trans (Nat.le_add_left a l) (Nat.le_of_lt h.1))
    match Inc.unshift (a := a) (l := y - a) (ys := ys) (by rw [hy]; exact h.2) with
    | ⟨zs, h2, e⟩ =>
      refine ⟨(y - a) :: zs, ⟨?_, h2⟩, ?_⟩
      · refine Nat.lt_of_add_lt_add_right (n := a) ?_
        rw [hy]; exact h.1
      · show y :: ys = (y - a + a) :: _
        rw [hy, e]

theorem mem_mp_of {α β : Type} {f : α → β} {x : α} : ∀ {l : List α}, x ∈ l → f x ∈ mp f l
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_mp_of h)

theorem Sidon.unshift {a : Nat} {zs : List Nat} (h : Sidon (mp (fun z => z + a) zs)) : Sidon zs := by
  intro p hp q hq c hc d hd e
  have e2 : (p + a) + (q + a) = (c + a) + (d + a) := by
    rw [Nat.add_add_add_comm, e, Nat.add_add_add_comm]
  match h _ (mem_mp_of hp) _ (mem_mp_of hq) _ (mem_mp_of hc) _ (mem_mp_of hd) e2 with
  | .inl ⟨x, y⟩ => exact .inl ⟨nadd_right_cancel x, nadd_right_cancel y⟩
  | .inr ⟨x, y⟩ => exact .inr ⟨nadd_right_cancel x, nadd_right_cancel y⟩

/-! ### Upper limits -/

/-- `gs = [g_{J-1}, …, g_1]` : there is no Golomb ruler with `j` marks in `[1, g_j]`. -/
def GOK : List Nat → Prop
  | [] => True
  | g :: gs => ¬ HasDGR 1 (gs.length + 1) g ∧ GOK gs

theorem single {J N : Nat} {r : List Nat} (h : r.length = J) (hd : Distinct r) (h1 : ∀ x, x ∈ r → 1 ≤ x)
    (h2 : ∀ x, x ∈ r → x ≤ N) (hS : Sidon r) : HasDGR 1 J N := by
  have key : ∀ s, s ∈ [r] → s = r := fun s hs => by
    cases hs with
    | head => rfl
    | tail _ a => exact nomatch a
  refine ⟨[r], IsDGR.mk rfl ?_ ?_ ?_ ?_ ?_ (And.intro (fun _ a => nomatch a) trivial)⟩
  · intro s hs; rw [key s hs]; exact h
  · intro s hs; rw [key s hs]; exact hd
  · intro s hs; rw [key s hs]; exact h1
  · intro s hs; rw [key s hs]; exact h2
  · intro s hs; rw [key s hs]; exact hS

theorem up_of {N : Nat} : ∀ (gs ys : List Nat) (l : Nat), GOK gs → Inc l ys → (∀ y, y ∈ ys → y ≤ N) → Sidon ys →
    ys.length = gs.length → UpH (mp (fun g => N - g) gs) ys
  | [], [], _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, _, _, e => nomatch e
  | _ :: _, [], _, _, _, _, _, e => nomatch e
  | g :: gs, y :: ys, l, hg, hi, hN, hS, e => by
    refine ⟨?_, up_of gs ys y hg.2 hi.2 (fun z hz => hN z (.tail _ hz)) (hS.sub (fun z hz => .tail _ hz))
      (Nat.succ.inj e)⟩
    match Nat.lt_or_ge N (y + g) with
    | .inr h =>
      have : y ≤ N - g := by
        have h3 : N - g + g = N := nsub_add_cancel (Nat.le_trans (Nat.le_add_left g y) h)
        exact DisjointGolomb.le_of_add_le_add_right g (h3.symm ▸ h : y + g ≤ N - g + g)
      exact this
    | .inl h =>
      refine absurd ?_ hg.1
      have h1y : 1 ≤ y := Nat.lt_of_le_of_lt (Nat.zero_le l) hi.1
      have hy : 1 + (y - 1) = y := nadd_sub_of_le h1y
      match Inc.unshift (a := y - 1) (l := 1) (ys := ys) (by rw [hy]; exact hi.2) with
      | ⟨zs, h2, ez⟩ =>
        have es : y :: ys = mp (fun z => z + (y - 1)) (1 :: zs) := by
          show y :: ys = (1 + (y - 1)) :: _
          rw [hy, ← ez]
        rw [es] at hS hN
        refine single (r := 1 :: zs) ?_ ?_ ?_ ?_ hS.unshift
        · show zs.length + 1 = gs.length + 1
          rw [← len_mp (fun z => z + (y - 1)) zs, ← ez]; exact e
        · exact ⟨fun a => Nat.lt_irrefl _ (h2.lt _ a), h2.distinct⟩
        · intro x hx
          match mem_hd hx with
          | .inl a => exact Nat.le_of_eq a.symm
          | .inr a => exact Nat.le_of_lt (h2.lt _ a)
        · intro x hx
          have a : x + (y - 1) ≤ N := hN _ (mem_mp_of hx)
          have b : N ≤ g + (y - 1) := by
            rw [← hy, Nat.add_comm, Nat.add_comm 1, ← Nat.add_assoc] at h
            exact Nat.le_of_lt_succ h
          exact DisjointGolomb.le_of_add_le_add_right _ (Nat.le_trans a b)

/-- Completeness: a Golomb ruler `r` in `[1,N]` is the translate by `a` of a listed ruler `t`. -/
theorem en_all {N : Nat} {gs : List Nat} (hg : GOK gs) {r : List Nat} (hl : r.length = gs.length + 1)
    (hd : Distinct r) (h1 : ∀ x, x ∈ r → 1 ≤ x) (h2 : ∀ x, x ∈ r → x ≤ N) (hS : Sidon r) :
    ∃ t, t ∈ en (mp (fun g => N - g) gs) [1] 1 1 ∧ Distinct t ∧ t ≠ [] ∧
      t.length = gs.length + 1 ∧ ∃ a, ∀ x, x ∈ t → x + a ∈ r := by
  match sorted_of hd h1 h2 with
  | ⟨[], _, _, e⟩ => rw [hl] at e; exact nomatch e
  | ⟨y :: ys, hi, hs, e⟩ =>
    have h1y : 1 ≤ y := hi.1
    have hy : 1 + (y - 1) = y := nadd_sub_of_le h1y
    match Inc.unshift (a := y - 1) (l := 1) (ys := ys) (by rw [hy]; exact hi.2) with
    | ⟨zs, h2z, ez⟩ =>
      have es : y :: ys = mp (fun z => z + (y - 1)) (1 :: zs) := by
        show y :: ys = (1 + (y - 1)) :: _
        rw [hy, ← ez]
      have hS1 : Sidon (1 :: zs) := by
        have := hS.sub hs
        rw [es] at this; exact this.unshift
      have back : ∀ x, x ∈ 1 :: zs → x + (y - 1) ∈ r := fun x hx => hs _ (by rw [es]; exact mem_mp_of hx)
      have sub : ∀ x, x ∈ rv zs [1] → x ∈ 1 :: zs := fun x hx => match mem_rv zs hx with
        | .inl a => .tail _ a
        | .inr a => match mem_hd a with
          | .inl b => b ▸ .head _
          | .inr b => nomatch b
      have one : ∀ m, m ∈ [1] → m ≤ 1 := fun m hm => match mem_hd hm with
        | .inl b => Nat.le_of_eq b
        | .inr b => nomatch b
      have hz : zs.length = gs.length := by
        rw [← len_mp (fun z => z + (y - 1)) zs, ← ez]
        exact Nat.succ.inj (e.trans hl)
      refine ⟨rv zs [1], ?_, ?_, ?_, ?_, y - 1, fun x hx => back x (sub x hx)⟩
      · refine en_complete _ zs [1] 1 1 InvD.start h2z ?_ (hS1.sub sub) ⟨fun a => (nomatch a), trivial⟩ one
        refine up_of gs zs 1 hg h2z (fun z hz => Nat.le_trans (Nat.le_add_right _ _) (h2 _ (back z (.tail _ hz))))
          (hS1.sub (fun z hz => .tail _ hz)) hz
      · exact distinct_rv h2z ⟨fun a => (nomatch a), trivial⟩ one
      · intro a
        have : (1 : Nat) ∈ rv zs [1] := mem_rv_r zs (.head _)
        rw [a] at this; exact nomatch this
      · rw [len_rv, hz]; rfl

end DisjointGolomb
