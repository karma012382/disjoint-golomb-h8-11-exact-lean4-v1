import DisjointGolomb.Search.Enumeration

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  The search in the order of weights and its soundness.
  Give every mark `x` a weight `w x ≥ 0`.  The total weight of disjoint rulers is at most `Σ_{x ≤ N} w x`.  When the
  rulers are chosen in increasing order of weight and `k` of them are still to be chosen, the next one weighs at
  most the remaining budget divided by `k`.
-/

namespace DisjointGolomb

/-- A ruler with its weight. -/
structure It where
  c : Nat
  m : List Nat

/-- Evaluate a number before passing it on (`onV f n = f n`). -/
def onV {α : Type} (f : Nat → α) : Nat → α
  | 0 => f 0
  | n + 1 => f (Nat.succ n)

theorem onV_eq {α : Type} (f : Nat → α) : ∀ n, onV f n = f n
  | 0 => rfl
  | _ + 1 => rfl

/-- The weight of the mark `x`: digit `x` of the large number `W` in base `2^20`. -/
def wt (W x : Nat) : Nat := Nat.mod (Nat.shiftRight W (Nat.mul 20 x)) 1048576

def wsum (W : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => wt W x + wsum W l

def tot (W : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => wt W (n + 1) + tot W n

/-- The translate `t + a` with its weight. -/
def mkI (W a : Nat) : List Nat → List Nat → Nat → It
  | [], acc, c => ⟨c, acc⟩
  | x :: t, acc, c => onV (fun y => onV (fun c' => mkI W a t (y :: acc) c') (Nat.add c (wt W y))) (Nat.add x a)

def shf (W : Nat) (t : List Nat) : Nat → List It → List It
  | 0, R => R
  | a + 1, R => mkI W a t [] 0 :: shf W t a R

def hd0 : List Nat → Nat
  | [] => 0
  | x :: _ => x

/-- All translates of the listed rulers inside `[1,N]`. -/
def items (W N : Nat) : List (List Nat) → List It
  | [] => []
  | t :: L => shf W t (Nat.sub (Nat.add N 1) (hd0 t)) (items W N L)

def ins (x : It) (f : List It → List It) : List It → List It
  | [] => x :: f []
  | y :: b => cond (Nat.ble x.c y.c) (x :: f (y :: b)) (y :: ins x f b)

def mrg : List It → List It → List It
  | [], b => b
  | x :: a, b => ins x (mrg a) b

def half : Bool → List It → List It
  | _, [] => []
  | true, x :: L => x :: half false L
  | false, _ :: L => half true L

def isort : List It → List It
  | [] => []
  | x :: L => ins x id (isort L)

def msort : Nat → List It → List It
  | 0, L => isort L
  | n + 1, L => mrg (msort n (half true L)) (msort n (half false L))

def mask : List Nat → Nat → Nat
  | [], M => M
  | x :: t, M => mask t (Nat.add M (Nat.pow 2 x))

def free (M : Nat) (r : List Nat) : Bool := allB (fun x => cond (bit M x) false true) r

def filt (M : Nat) : List It → List It
  | [] => []
  | s :: L => cond (free M s.m) (s :: filt M L) (filt M L)

def lp (stop : It → Bool) (f : It → List It → Bool) : List It → Bool
  | [] => true
  | s :: L => cond (stop s) true (cond (f s L) (lp stop f L) false)

/-- No `k` disjoint members of `L`, which is sorted by weight, have total weight at most `d`. -/
def noW : Nat → Nat → List It → Bool
  | 0, _, _ => false
  | k + 1, d, L => lp (fun s => Nat.ble (Nat.add d 1) (Nat.mul (k + 1) s.c))
      (fun s L' => onV (fun M => onV (fun d' => noW k d' (filt M L')) (Nat.sub d s.c)) (mask s.m 0)) L

/-! ### Sorting -/

def Asc : List It → Prop
  | [] => True
  | x :: L => (∀ y, y ∈ L → x.c ≤ y.c) ∧ Asc L

theorem mem_cons_or {α : Type} {a x : α} {t : List α} (h : a ∈ x :: t) : a = x ∨ a ∈ t := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

/-- `f` inserts the members of `a` into a sorted list. -/
def Good (f : List It → List It) (a : List It) : Prop :=
  ∀ b, (∀ y, y ∈ f b → y ∈ a ∨ y ∈ b) ∧ (∀ y, y ∈ a ∨ y ∈ b → y ∈ f b) ∧ (Asc b → Asc (f b))

theorem ble_true_or (a b : Nat) : (Nat.ble a b = true ∧ a ≤ b) ∨ (Nat.ble a b = false ∧ b ≤ a) := by
  match Nat.lt_or_ge b a with
  | .inl h => exact .inr ⟨ble_false h, Nat.le_of_lt h⟩
  | .inr h => exact .inl ⟨Nat.ble_eq_true_of_le h, h⟩

theorem ins_good {x : It} {f : List It → List It} {a : List It} (hf : Good f a) (hx : ∀ y, y ∈ a → x.c ≤ y.c) :
    Good (ins x f) (x :: a) := by
  intro b
  induction b with
  | nil =>
    have h := hf []
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun _ => ⟨fun y hy => ?_, h.2.2 trivial⟩⟩
    · match mem_cons_or hy with
      | .inl e => exact .inl (e ▸ .head _)
      | .inr e => exact (h.1 y e).imp (.tail _) id
    · match hy with
      | .inl p => match mem_cons_or p with
        | .inl e => exact e ▸ .head _
        | .inr e => exact .tail _ (h.2.1 y (.inl e))
      | .inr p => exact nomatch p
    · match h.1 y hy with
      | .inl p => exact hx y p
      | .inr p => exact nomatch p
  | cons z b ih =>
    show (∀ y, y ∈ cond (Nat.ble x.c z.c) (x :: f (z :: b)) (z :: ins x f b) → _) ∧
      (∀ y, _ → y ∈ cond (Nat.ble x.c z.c) (x :: f (z :: b)) (z :: ins x f b)) ∧
      (_ → Asc (cond (Nat.ble x.c z.c) (x :: f (z :: b)) (z :: ins x f b)))
    match ble_true_or x.c z.c with
    | .inl ⟨e, hle⟩ =>
      rw [e]
      have h := hf (z :: b)
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun ha => ⟨fun y hy => ?_, h.2.2 ha⟩⟩
      · match mem_cons_or hy with
        | .inl e => exact .inl (e ▸ .head _)
        | .inr e => exact (h.1 y e).imp (.tail _) id
      · match hy with
        | .inl p => match mem_cons_or p with
          | .inl e => exact e ▸ .head _
          | .inr e => exact .tail _ (h.2.1 y (.inl e))
        | .inr p => exact .tail _ (h.2.1 y (.inr p))
      · match h.1 y hy with
        | .inl p => exact hx y p
        | .inr p => match mem_cons_or p with
          | .inl e => exact e ▸ hle
          | .inr e => exact Nat.le_trans hle (ha.1 y e)
    | .inr ⟨e, hle⟩ =>
      rw [e]
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun ha => ⟨fun y hy => ?_, ih.2.2 ha.2⟩⟩
      · match mem_cons_or hy with
        | .inl e => exact .inr (e ▸ .head _)
        | .inr e => exact (ih.1 y e).imp id (.tail _)
      · match hy with
        | .inl p => exact .tail _ (ih.2.1 y (.inl p))
        | .inr p => match mem_cons_or p with
          | .inl e => exact e ▸ .head _
          | .inr e => exact .tail _ (ih.2.1 y (.inr e))
      · match ih.1 y hy with
        | .inl p => match mem_cons_or p with
          | .inl e => exact e ▸ hle
          | .inr e => exact Nat.le_trans hle (hx y e)
        | .inr p => exact ha.1 y p

theorem mrg_good : ∀ {a : List It}, Asc a → Good (mrg a) a
  | [], _ => fun _ => ⟨fun _ h => .inr h, fun _ h => match h with
      | .inl p => nomatch p
      | .inr p => p, id⟩
  | _ :: _, h => ins_good (mrg_good h.2) h.1

theorem id_good : Good id [] := fun _ => ⟨fun _ h => .inr h, fun _ h => match h with
  | .inl p => nomatch p
  | .inr p => p, id⟩

theorem isort_ok : ∀ L : List It, Asc (isort L) ∧ ∀ y, y ∈ L → y ∈ isort L
  | [] => ⟨trivial, fun _ h => h⟩
  | x :: L => by
    have ih := isort_ok L
    have h := ins_good (x := x) id_good (fun _ a => nomatch a) (isort L)
    refine ⟨h.2.2 ih.1, fun y hy => h.2.1 y ?_⟩
    match mem_cons_or hy with
    | .inl e => exact .inl (e ▸ .head _)
    | .inr e => exact .inr (ih.2 y e)

theorem mem_half {y : It} : ∀ {L : List It}, y ∈ L → (y ∈ half true L ∨ y ∈ half false L)
  | _ :: _, .head _ => .inl (.head _)
  | _ :: _, .tail _ h => match mem_half h with
    | .inl a => .inr a
    | .inr a => .inl (.tail _ a)

theorem msort_ok : ∀ (n : Nat) (L : List It), Asc (msort n L) ∧ ∀ y, y ∈ L → y ∈ msort n L
  | 0, L => isort_ok L
  | n + 1, L => by
    have h1 := msort_ok n (half true L)
    have h2 := msort_ok n (half false L)
    have h := mrg_good h1.1 (msort n (half false L))
    exact ⟨h.2.2 h2.1, fun y hy => h.2.1 y ((mem_half hy).imp (h1.2 y) (h2.2 y))⟩

/-! ### Meaning of the data -/

theorem mkI_eq (W a : Nat) : ∀ (t acc : List Nat) (c : Nat), c = wsum W acc →
    (mkI W a t acc c).c = wsum W (mkI W a t acc c).m ∧
    ∀ x, x ∈ (mkI W a t acc c).m → x ∈ acc ∨ ∃ y, y ∈ t ∧ x = y + a
  | [], _, _, h => ⟨h, fun _ hx => .inl hx⟩
  | x :: t, acc, c, h => by
    have e : mkI W a (x :: t) acc c = mkI W a t ((x + a) :: acc) (c + wt W (x + a)) := by
      show onV (fun y => onV (fun c' => mkI W a t (y :: acc) c') (Nat.add c (wt W y))) (Nat.add x a) = _
      rw [onV_eq, onV_eq]; rfl
    rw [e]
    have ih := mkI_eq W a t ((x + a) :: acc) (c + wt W (x + a)) (by rw [h, Nat.add_comm]; rfl)
    refine ⟨ih.1, fun z hz => ?_⟩
    match ih.2 z hz with
    | .inr ⟨y, hy, e⟩ => exact .inr ⟨y, .tail _ hy, e⟩
    | .inl p => match mem_hd p with
      | .inl e => exact .inr ⟨x, .head _, e⟩
      | .inr e => exact .inl e

theorem mkI_mono (W a : Nat) : ∀ (t acc : List Nat) (c : Nat) (x : Nat), x ∈ acc → x ∈ (mkI W a t acc c).m
  | [], _, _, _, h => h
  | x :: t, acc, c, z, h => by
    show z ∈ (onV (fun y => onV (fun c' => mkI W a t (y :: acc) c') (Nat.add c (wt W y))) (Nat.add x a)).m
    rw [onV_eq, onV_eq]; exact mkI_mono W a t _ _ z (.tail _ h)

theorem mkI_ne (W a : Nat) : ∀ (t : List Nat), t ≠ [] → (mkI W a t [] 0).m ≠ []
  | [], h => absurd rfl h
  | x :: t, _ => by
    intro e
    have : (x + a) ∈ (mkI W a (x :: t) [] 0).m := by
      show _ ∈ (onV (fun y => onV (fun c' => mkI W a t (y :: []) c') (Nat.add 0 (wt W y))) (Nat.add x a)).m
      rw [onV_eq, onV_eq]; exact mkI_mono W a t _ _ _ (.head _)
    rw [e] at this; exact nomatch this

theorem mkI_len (W a : Nat) : ∀ (t acc : List Nat) (c : Nat), (mkI W a t acc c).m.length = t.length + acc.length
  | [], _, _ => (Nat.zero_add _).symm
  | x :: t, acc, c => by
    show (onV (fun y => onV (fun c' => mkI W a t (y :: acc) c') (Nat.add c (wt W y))) (Nat.add x a)).m.length = _
    rw [onV_eq, onV_eq, mkI_len W a t]
    exact (Nat.succ_add_eq_add_succ _ _).symm

theorem mkI_distinct (W a : Nat) : ∀ (t acc : List Nat) (c : Nat), Distinct t → Distinct acc →
    (∀ x, x ∈ t → ¬ (x + a ∈ acc)) → Distinct (mkI W a t acc c).m
  | [], _, _, _, h, _ => h
  | x :: t, acc, c, h1, h2, h3 => by
    show Distinct (onV (fun y => onV (fun c' => mkI W a t (y :: acc) c') (Nat.add c (wt W y))) (Nat.add x a)).m
    rw [onV_eq, onV_eq]
    refine mkI_distinct W a t _ _ h1.2 ⟨h3 x (.head _), h2⟩ (fun y hy hm => ?_)
    match mem_hd hm with
    | .inl e => exact h1.1 (nadd_right_cancel e ▸ hy)
    | .inr e => exact h3 y (.tail _ hy) e

theorem mem_shf_r {W : Nat} {t : List Nat} {y : It} {R : List It} (h : y ∈ R) : ∀ n, y ∈ shf W t n R
  | 0 => h
  | n + 1 => .tail _ (mem_shf_r h n)

theorem mem_shf {W : Nat} {t : List Nat} {a : Nat} {R : List It} : ∀ {n : Nat}, a < n → mkI W a t [] 0 ∈ shf W t n R
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    match eq_or_ne a n with
    | .inl e => rw [e]; exact .head _
    | .inr e => exact .tail _ (mem_shf (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) e))

theorem mem_items {W N a : Nat} {t : List Nat} (ha : hd0 t + a ≤ N) : ∀ {L : List (List Nat)}, t ∈ L →
    mkI W a t [] 0 ∈ items W N L
  | _ :: _, .head _ => by
    refine mem_shf ?_
    show a < N + 1 - hd0 t
    have h : N + 1 - hd0 t + hd0 t = N + 1 :=
      nsub_add_cancel (Nat.le_trans (Nat.le_add_right _ a) (Nat.le_succ_of_le ha))
    refine Nat.lt_of_add_lt_add_right (n := hd0 t) ?_
    rw [h, Nat.add_comm]; exact Nat.lt_succ_of_le ha
  | _ :: _, .tail _ h => mem_shf_r (mem_items ha h) _

/-! ### Disjointness -/

theorem mask_bit : ∀ (r : List Nat) (M : Nat), Distinct r → (∀ x, x ∈ r → bit M x = false) →
    ∀ e, bit (mask r M) e = true → e ∈ r ∨ bit M e = true
  | [], _, _, _, _, h => .inr h
  | x :: r, M, hd, hM, e, h => by
    have hx := hM x (.head _)
    have h' : ∀ z, z ∈ r → bit (M + 2 ^ x) z = false := fun z hz => by
      match e1 : bit (M + 2 ^ x) z with
      | false => rfl
      | true => match bit_add x z M hx e1 with
        | .inl a => exact absurd (a ▸ hz) hd.1
        | .inr a => rw [hM z (.tail _ hz)] at a; exact nomatch a
    match mask_bit r (M + 2 ^ x) hd.2 h' e h with
    | .inl a => exact .inl (.tail _ a)
    | .inr a => match bit_add x e M hx a with
      | .inl b => exact .inl (b ▸ .head _)
      | .inr b => exact .inr b

theorem free_of {r s : List Nat} (hr : Distinct r) (h : Disj r s) : free (mask r 0) s = true :=
  allB_of fun x hx => by
    match e : bit (mask r 0) x with
    | false => rfl
    | true => match mask_bit r 0 hr (fun z _ => bit_zero z) x e with
      | .inl a => exact absurd hx (h x a)
      | .inr a => rw [bit_zero] at a; exact nomatch a

theorem mem_filt {M : Nat} {t : It} (h : free M t.m = true) : ∀ {L : List It}, t ∈ L → t ∈ filt M L
  | _ :: _, .head _ => by
    show t ∈ cond (free M t.m) _ _
    rw [h]; exact .head _
  | s :: L, .tail _ ht => by
    show t ∈ cond (free M s.m) _ _
    have := mem_filt h ht
    cases free M s.m with
    | true => exact .tail _ this
    | false => exact this

theorem asc_filt {M : Nat} : ∀ {L : List It}, Asc L → Asc (filt M L) ∧ ∀ y, y ∈ filt M L → y ∈ L
  | [], _ => ⟨trivial, fun _ h => h⟩
  | s :: L, h => by
    have ih := asc_filt (M := M) h.2
    show Asc (cond (free M s.m) _ _) ∧ ∀ y, y ∈ cond (free M s.m) _ _ → _
    cases free M s.m with
    | true => exact ⟨⟨fun y hy => h.1 y (ih.2 y hy), ih.1⟩, fun y hy => match mem_cons_or hy with
        | .inl e => e ▸ .head _
        | .inr e => .tail _ (ih.2 y e)⟩
    | false => exact ⟨ih.1, fun y hy => .tail _ (ih.2 y hy)⟩

/-! ### The search -/

/-- Rulers at different positions are disjoint. -/
def PW : List It → Prop
  | [] => True
  | r :: T => (∀ s, s ∈ T → Disj r.m s.m) ∧ PW T

def csum : List It → Nat
  | [] => 0
  | t :: T => t.c + csum T

theorem csum_ge {c : Nat} : ∀ {T : List It}, (∀ t, t ∈ T → c ≤ t.c) → T.length * c ≤ csum T
  | [], _ => Nat.le_of_eq (Nat.zero_mul c)
  | t :: T, h => by
    show (T.length + 1) * c ≤ t.c + csum T
    rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (h t (.head _)) (csum_ge (fun s hs => h s (.tail _ hs)))

theorem listeq_or : ∀ r s : List Nat, r = s ∨ r ≠ s
  | [], [] => .inl rfl
  | [], _ :: _ => .inr (fun e => nomatch e)
  | _ :: _, [] => .inr (fun e => nomatch e)
  | x :: r, y :: s => match eq_or_ne x y, listeq_or r s with
    | .inl a, .inl b => .inl (by rw [a, b])
    | .inr a, _ => .inr (fun e => a (List.cons.inj e).1)
    | .inl _, .inr b => .inr (fun e => b (List.cons.inj e).2)

theorem it_eq_or : ∀ r s : It, r = s ∨ r ≠ s
  | ⟨c, m⟩, ⟨c', m'⟩ => match eq_or_ne c c', listeq_or m m' with
    | .inl a, .inl b => .inl (by rw [a, b])
    | .inr a, _ => .inr (fun e => a (congrArg It.c e))
    | .inl _, .inr b => .inr (fun e => b (congrArg It.m e))

theorem mem_or_it (r : It) : ∀ T : List It, r ∈ T ∨ ¬ (r ∈ T)
  | [] => .inr (fun h => nomatch h)
  | s :: T => match it_eq_or r s with
    | .inl e => .inl (e ▸ .head _)
    | .inr e => match mem_or_it r T with
      | .inl h => .inl (.tail _ h)
      | .inr h => .inr (fun a => match mem_cons_or a with
        | .inl b => e b
        | .inr b => h b)

theorem disj_symm {r s : List Nat} (h : Disj r s) : Disj s r := fun x hx hx' => h x hx' hx

theorem take_out {r : It} : ∀ {T : List It}, r ∈ T → PW T →
    ∃ T' : List It, T'.length + 1 = T.length ∧ PW T' ∧ (∀ t, t ∈ T' → t ∈ T ∧ Disj r.m t.m) ∧ csum T = r.c + csum T'
  | _ :: T, .head _, h => ⟨T, rfl, h.2, fun t ht => ⟨.tail _ ht, h.1 t ht⟩, rfl⟩
  | s :: T, .tail _ hr, h => match take_out hr h.2 with
    | ⟨T', a, b, c, d⟩ => ⟨s :: T', congrArg (· + 1) a, ⟨fun t ht => h.1 t (c t ht).1, b⟩, fun t ht => by
        match mem_cons_or ht with
        | .inl e => rw [e]; exact ⟨.head _, disj_symm (h.1 r hr)⟩
        | .inr e => exact ⟨.tail _ (c t e).1, (c t e).2⟩, by
        show s.c + csum T = r.c + (s.c + csum T')
        rw [d, Nat.add_left_comm]⟩

/-- The conditions on a chosen family `T`. -/
structure Fam (k d : Nat) (L T : List It) : Prop where
  len : T.length = k
  mem : ∀ t, t ∈ T → t ∈ L
  pw : PW T
  ne : ∀ t, t ∈ T → t.m ≠ []
  dis : ∀ t, t ∈ T → Distinct t.m
  sum : csum T ≤ d

theorem lp_sound {k d : Nat} {f : It → List It → Bool}
    (hf : ∀ s L, f s L = true → Asc L → Distinct s.m → ∀ T, Fam k (d - s.c) (filt (mask s.m 0) L) T → False) :
    ∀ L, lp (fun s => Nat.ble (d + 1) ((k + 1) * s.c)) f L = true → Asc L → ∀ T, Fam (k + 1) d L T → False
  | [], _, _, [], h => nomatch h.len
  | [], _, _, t :: _, h => nomatch h.mem t (.head _)
  | s :: L, hl, ha, T, h => by
    have hl' : cond (Nat.ble (d + 1) ((k + 1) * s.c)) true
      (cond (f s L) (lp (fun s => Nat.ble (d + 1) ((k + 1) * s.c)) f L) false) = true := hl
    match e : Nat.ble (d + 1) ((k + 1) * s.c) with
    | true =>
      have h1 : d + 1 ≤ (k + 1) * s.c := Nat.le_of_ble_eq_true e
      have h2 : T.length * s.c ≤ csum T := csum_ge (fun t ht => match mem_cons_or (h.mem t ht) with
        | .inl a => Nat.le_of_eq (congrArg It.c a.symm)
        | .inr a => ha.1 t a)
      rw [h.len] at h2
      exact Nat.not_succ_le_self d (Nat.le_trans h1 (Nat.le_trans h2 h.sum))
    | false =>
      rw [e] at hl'
      have hl2 := cond_split hl'
      match mem_or_it s T with
      | .inl a => match take_out a h.pw with
        | ⟨T', p, q, u, v⟩ =>
          have hs := h.sum
          rw [v] at hs
          refine hf s L hl2.1 ha.2 (h.dis s a) T' ⟨Nat.succ.inj (p.trans h.len), fun t ht => ?_, q,
            fun t ht => h.ne t (u t ht).1, fun t ht => h.dis t (u t ht).1, ?_⟩
          · refine mem_filt (free_of (h.dis s a) (u t ht).2) ?_
            match mem_cons_or (h.mem t (u t ht).1) with
            | .inr b => exact b
            | .inl b =>
              have hd := (u t ht).2
              rw [b] at hd
              have hn := h.ne s a
              match hm : s.m with
              | [] => exact absurd hm hn
              | x :: _ => rw [hm] at hd; exact absurd (List.Mem.head _) (hd x (.head _))
          · have : csum T' + s.c ≤ (d - s.c) + s.c := by
              rw [nsub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hs), Nat.add_comm]; exact hs
            exact DisjointGolomb.le_of_add_le_add_right _ this
      | .inr a => exact lp_sound hf L hl2.2 ha.2 T ⟨h.len, fun t ht => (match mem_cons_or (h.mem t ht) with
          | .inl b => absurd (b ▸ ht) a
          | .inr b => b), h.pw, h.ne, h.dis, h.sum⟩

theorem noW_sound : ∀ (k d : Nat) (L : List It), noW k d L = true → Asc L → ∀ T, Fam k d L T → False
  | 0, _, _, h => nomatch h
  | k + 1, d, L, h => lp_sound (k := k) (d := d) (fun s L' h' ha _ T hT => by
      have e : noW k (d - s.c) (filt (mask s.m 0) L') = true := by
        have h2 : onV (fun M => onV (fun d' => noW k d' (filt M L')) (Nat.sub d s.c)) (mask s.m 0) = true := h'
        rw [onV_eq, onV_eq] at h2; exact h2
      exact noW_sound k _ _ e (asc_filt ha).1 T hT) L h

/-! ### Sums of weights -/

theorem wsum_app (W : Nat) : ∀ a b : List Nat, wsum W (app a b) = wsum W a + wsum W b
  | [], _ => (Nat.zero_add _).symm
  | x :: a, b => by
    show wt W x + wsum W (app a b) = wt W x + wsum W a + wsum W b
    rw [wsum_app W a b, Nat.add_assoc]

theorem wsum_del {W y : Nat} : ∀ {l : List Nat}, wsum W l ≤ wt W y + wsum W (del y l)
  | [] => Nat.zero_le _
  | x :: l => by
    unfold del
    match Nat.decEq x y with
    | .isTrue e => exact Nat.le_of_eq (congrArg (fun z => wt W z + wsum W l) e)
    | .isFalse _ =>
      show wt W x + wsum W l ≤ wt W y + (wt W x + wsum W (del y l))
      rw [Nat.add_left_comm]
      exact Nat.add_le_add_left (wsum_del (l := l)) _

theorem wsum_le (W : Nat) : ∀ (N : Nat) (l : List Nat), Distinct l → (∀ x, x ∈ l → 1 ≤ x) →
    (∀ x, x ∈ l → x ≤ N) → wsum W l ≤ tot W N
  | 0, [], _, _, _ => Nat.le_refl 0
  | 0, x :: _, _, h1, h2 => absurd (Nat.le_trans (h1 x (.head _)) (h2 x (.head _))) (Nat.not_succ_le_self 0)
  | N + 1, l, hd, h1, h2 => by
    have hd' := distinct_del (y := N + 1) hd
    have := wsum_le W N (del (N + 1) l) hd'.1 (fun x hx => h1 x (mem_del hx)) (fun x hx => by
      have a := h2 x (mem_del hx)
      match eq_or_ne x (N + 1) with
      | .inl e => exact absurd (e ▸ hx) hd'.2
      | .inr e => exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne a e))
    exact Nat.le_trans wsum_del (Nat.add_le_add_left this _)

/-- The list `L` covers all Golomb rulers with `J = gs.length + 1` marks in `[1,M]`. -/
def Cov (gs : List Nat) (M : Nat) (L : List (List Nat)) : Prop :=
  GOK gs ∧ ∀ t, t ∈ en (mp (fun g => M - g) gs) [1] 1 1 → t ∈ L

theorem hd0_mem : ∀ {t : List Nat}, t ≠ [] → hd0 t ∈ t
  | [], h => absurd rfl h
  | _ :: _, _ => .head _

/-- Assign a listed item to every ruler. -/
theorem build {gs : List Nat} {M N W : Nat} {L : List (List Nat)} (hL : Cov gs M L) (hN : N ≤ M) :
    ∀ R : List (List Nat), (∀ r, r ∈ R → r.length = gs.length + 1) → (∀ r, r ∈ R → Distinct r) →
      (∀ r, r ∈ R → ∀ x, x ∈ r → 1 ≤ x) → (∀ r, r ∈ R → ∀ x, x ∈ r → x ≤ N) → (∀ r, r ∈ R → Sidon r) → PairDisj R →
      ∃ T : List It, T.length = R.length ∧ PW T ∧ ∀ t, t ∈ T → t ∈ items W N L ∧ t.m ≠ [] ∧ Distinct t.m ∧
        t.c = wsum W t.m ∧ t.m.length = gs.length + 1 ∧ ∃ r, r ∈ R ∧ ∀ x, x ∈ t.m → x ∈ r
  | [], _, _, _, _, _, _ => ⟨[], rfl, trivial, fun _ h => nomatch h⟩
  | r :: R, a, b, c, d, e, f => by
    match build (W := W) hL hN R (fun s hs => a s (.tail _ hs)) (fun s hs => b s (.tail _ hs)) (fun s hs => c s (.tail _ hs))
      (fun s hs => d s (.tail _ hs)) (fun s hs => e s (.tail _ hs)) f.2 with
    | ⟨T, h1, h2, h3⟩ =>
      match en_all hL.1 (a r (.head _)) (b r (.head _)) (c r (.head _))
        (fun x hx => Nat.le_trans (d r (.head _) x hx) hN) (e r (.head _)) with
      | ⟨t, ht, hd, hne, hlen, k, hk⟩ =>
        have hm := mkI_eq W k t [] 0 rfl
        have hs : ∀ x, x ∈ (mkI W k t [] 0).m → x ∈ r := fun x hx => match hm.2 x hx with
          | .inl p => nomatch p
          | .inr ⟨y, hy, q⟩ => q ▸ hk y hy
        refine ⟨mkI W k t [] 0 :: T, congrArg (· + 1) h1, ⟨fun s hs' x hx hx' => ?_, h2⟩, fun s hs' => ?_⟩
        · match (h3 s hs').2.2.2.2.2 with
          | ⟨r', hr', q⟩ => exact f.1 r' hr' x (hs x hx) (q x hx')
        · match mem_cons_or hs' with
          | .inl p =>
            rw [p]
            exact ⟨mem_items (d r (.head _) _ (hk _ (hd0_mem hne))) (hL.2 t ht), mkI_ne W k t hne,
              mkI_distinct W k t [] 0 hd trivial (fun _ _ q => nomatch q), hm.1, (mkI_len W k t [] 0).trans hlen,
              r, .head _, hs⟩
          | .inr p => match h3 s p with
            | ⟨q1, q2, q3, q4, q5, r', hr', q⟩ => exact ⟨q1, q2, q3, q4, q5, r', .tail _ hr', q⟩

theorem csum_flat {W : Nat} : ∀ {T : List It}, (∀ t, t ∈ T → t.c = wsum W t.m) → csum T = wsum W (flat (mp It.m T))
  | [], _ => rfl
  | t :: T, h => by
    show t.c + csum T = wsum W (app t.m (flat (mp It.m T)))
    rw [wsum_app, h t (.head _), csum_flat (fun s hs => h s (.tail _ hs))]

theorem pd_items : ∀ {T : List It}, PW T → PairDisj (mp It.m T)
  | [], _ => trivial
  | _ :: _, ⟨a, b⟩ => ⟨fun _ hs => match mem_mp hs with
      | ⟨t, ht, e⟩ => e ▸ a t ht, pd_items b⟩

/-- **Lower bound theorem.** If the enumeration is complete and the search returns `true`, then `[1,N]` does not
    contain `I` disjoint Golomb rulers with `J` marks. -/
theorem none_of {gs : List Nat} {M : Nat} {L : List (List Nat)} (hL : Cov gs M L) (W n I N : Nat) (hN : N ≤ M)
    (h : noW I (tot W N) (msort n (items W N L)) = true) : ¬ HasDGR I (gs.length + 1) N := by
  intro ⟨R, hR⟩
  match build (W := W) hL hN R hR.size hR.nodup hR.lower hR.upper hR.sidon hR.disj with
  | ⟨T, h1, h2, h3⟩ =>
    have hs := msort_ok n (items W N L)
    refine noW_sound I _ _ h hs.1 T ⟨h1.trans hR.count, fun t ht => hs.2 t (h3 t ht).1, h2,
      fun t ht => (h3 t ht).2.1, fun t ht => (h3 t ht).2.2.1, ?_⟩
    rw [csum_flat (fun t ht => (h3 t ht).2.2.2.1)]
    have key : ∀ x, x ∈ flat (mp It.m T) → ∃ r, r ∈ R ∧ x ∈ r := fun x hx => match mem_flat hx with
      | ⟨m, hm, a⟩ => match mem_mp hm with
        | ⟨t, ht, e⟩ => match (h3 t ht).2.2.2.2.2 with
          | ⟨r, hr, q⟩ => ⟨r, hr, q x (e ▸ a)⟩
    refine wsum_le W N _ (distinct_flat (fun m hm => ?_) (pd_items h2)) (fun x hx => ?_) (fun x hx => ?_)
    · match mem_mp hm with
      | ⟨t, ht, e⟩ => rw [e]; exact (h3 t ht).2.2.1
    · match key x hx with
      | ⟨r, hr, q⟩ => exact hR.lower r hr x q
    · match key x hx with
      | ⟨r, hr, q⟩ => exact hR.upper r hr x q

end DisjointGolomb
