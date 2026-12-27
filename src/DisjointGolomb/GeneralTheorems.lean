import DisjointGolomb.Foundations.Arithmetic
import DisjointGolomb.Definitions

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  General theorems for all `I`, `J`, `N`: the counting bound `I·J ≤ N`, enlarging the interval, joining two
  families, removing one ruler and one unit (`H(I+1,J) ≥ H(I,J)+1`), and the passage from partitions for
  `I₀, …, 2I₀-1` to all `I ≥ I₀`.
-/

namespace DisjointGolomb

/-! ### Lists -/

def app {α : Type} : List α → List α → List α
  | [], m => m
  | x :: l, m => x :: app l m

def mp {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: l => f x :: mp f l

theorem mem_app {α : Type} {x : α} : ∀ {l m : List α}, x ∈ app l m → x ∈ l ∨ x ∈ m
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | _ :: _, _, .tail _ h => match mem_app h with
    | .inl h => .inl (.tail _ h)
    | .inr h => .inr h

theorem mem_app_l {α : Type} {x : α} : ∀ {l : List α} (m : List α), x ∈ l → x ∈ app l m
  | _ :: _, _, .head _ => .head _
  | _ :: _, m, .tail _ h => .tail _ (mem_app_l m h)

theorem mem_app_r {α : Type} {x : α} : ∀ (l : List α) {m : List α}, x ∈ m → x ∈ app l m
  | [], _, h => h
  | _ :: l, _, h => .tail _ (mem_app_r l h)

theorem len_app {α : Type} : ∀ (l m : List α), (app l m).length = l.length + m.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (app l m).length + 1 = l.length + 1 + m.length
    rw [len_app l m]; exact Nat.add_right_comm _ _ _

theorem mem_mp {α β : Type} {f : α → β} {y : β} : ∀ {l : List α}, y ∈ mp f l → ∃ x, x ∈ l ∧ y = f x
  | x :: _, .head _ => ⟨x, .head _, rfl⟩
  | _ :: _, .tail _ h => match mem_mp h with
    | ⟨x, hx, e⟩ => ⟨x, .tail _ hx, e⟩

theorem len_mp {α β : Type} (f : α → β) : ∀ l : List α, (mp f l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mp f l)

/-! ### Translating a ruler -/

theorem distinct_mp {f : Nat → Nat} : ∀ {l : List Nat},
    (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) → Distinct l → Distinct (mp f l)
  | [], _, _ => trivial
  | x :: _, hf, ⟨h1, h2⟩ => ⟨fun h => match mem_mp h with
      | ⟨y, hy, e⟩ => h1 (hf x (.head _) y (.tail _ hy) e ▸ hy),
      distinct_mp (fun a ha b hb => hf a (.tail _ ha) b (.tail _ hb)) h2⟩

theorem disj_mp {f : Nat → Nat} {r s : List Nat}
    (hf : ∀ x, x ∈ r → ∀ y, y ∈ s → f x = f y → x = y) (h : Disj r s) : Disj (mp f r) (mp f s) := by
  intro z hz hz'
  match mem_mp hz, mem_mp hz' with
  | ⟨x, hx, e⟩, ⟨y, hy, e'⟩ => exact h x hx (hf x hx y hy (e.symm.trans e') ▸ hy)

theorem pd_mp {f : Nat → Nat} : ∀ {R : List (List Nat)},
    (∀ r, r ∈ R → ∀ s, s ∈ R → ∀ x, x ∈ r → ∀ y, y ∈ s → f x = f y → x = y) →
    PairDisj R → PairDisj (mp (mp f) R)
  | [], _, _ => trivial
  | r :: R, hf, ⟨h1, h2⟩ => ⟨fun s hs => match mem_mp hs with
      | ⟨t, ht, e⟩ => by
        rw [e]; exact disj_mp (fun x hx y hy => hf r (.head _) t (.tail _ ht) x hx y hy) (h1 t ht),
      pd_mp (fun a ha b hb => hf a (.tail _ ha) b (.tail _ hb)) h2⟩

theorem up_inj {k x y : Nat} (h : x + k = y + k) : x = y := add_right_cancel h

theorem sidon_up (k : Nat) {r : List Nat} (h : Sidon r) : Sidon (mp (· + k) r) := by
  intro a ha b hb c hc d hd e
  match mem_mp ha, mem_mp hb, mem_mp hc, mem_mp hd with
  | ⟨a', ha', ea⟩, ⟨b', hb', eb⟩, ⟨c', hc', ec⟩, ⟨d', hd', ed⟩ =>
    subst ea eb ec ed
    have e' : a' + b' = c' + d' := by
      have : (a' + b') + (k + k) = (c' + d') + (k + k) := by
        have e1 : (a' + b') + (k + k) = (a' + k) + (b' + k) := by nring [a', b', k]
        have e2 : (c' + d') + (k + k) = (c' + k) + (d' + k) := by nring [c', d', k]
        exact e1.trans (e.trans e2.symm)
      exact add_right_cancel this
    match h a' ha' b' hb' c' hc' d' hd' e' with
    | .inl ⟨p, q⟩ => exact .inl ⟨congrArg (· + k) p, congrArg (· + k) q⟩
    | .inr ⟨p, q⟩ => exact .inr ⟨congrArg (· + k) p, congrArg (· + k) q⟩

theorem IsDGR.up {I J N : Nat} {R : List (List Nat)} (k : Nat) (h : IsDGR I J N R) :
    IsDGR I J (N + k) (mp (mp (· + k)) R) where
  count := (len_mp _ R).trans h.count
  size := fun r hr => match mem_mp hr with
    | ⟨s, hs, e⟩ => by rw [e, len_mp]; exact h.size s hs
  nodup := fun r hr => match mem_mp hr with
    | ⟨s, hs, e⟩ => by rw [e]; exact distinct_mp (fun _ _ _ _ => up_inj) (h.nodup s hs)
  lower := fun r hr x hx => match mem_mp hr with
    | ⟨s, hs, e⟩ => by
      rw [e] at hx
      match mem_mp hx with
      | ⟨y, hy, e'⟩ => rw [e']; exact Nat.le_trans (h.lower s hs y hy) (Nat.le_add_right _ _)
  upper := fun r hr x hx => match mem_mp hr with
    | ⟨s, hs, e⟩ => by
      rw [e] at hx
      match mem_mp hx with
      | ⟨y, hy, e'⟩ => rw [e']; exact Nat.add_le_add_right (h.upper s hs y hy) k
  sidon := fun r hr => match mem_mp hr with
    | ⟨s, hs, e⟩ => by rw [e]; exact sidon_up k (h.sidon s hs)
  disj := pd_mp (fun _ _ _ _ _ _ _ _ => up_inj) h.disj

/-- The marks of a translated ruler exceed `k`. -/
theorem up_gt {I J N : Nat} {R : List (List Nat)} (k : Nat) (h : IsDGR I J N R) :
    ∀ r, r ∈ mp (mp (· + k)) R → ∀ x, x ∈ r → k + 1 ≤ x := by
  intro r hr x hx
  match mem_mp hr with
  | ⟨s, hs, e⟩ =>
    rw [e] at hx
    match mem_mp hx with
    | ⟨y, hy, e'⟩ =>
      have := h.lower s hs y hy
      rw [e']; lin [k, y] using this

theorem pd_app : ∀ {R S : List (List Nat)}, PairDisj R → PairDisj S →
    (∀ r, r ∈ R → ∀ s, s ∈ S → Disj r s) → PairDisj (app R S)
  | [], _, _, hS, _ => hS
  | r :: _, _, ⟨h1, h2⟩, hS, h => ⟨fun s hs => match mem_app hs with
      | .inl a => h1 s a
      | .inr a => h r (.head _) s a, pd_app h2 hS (fun a ha => h a (.tail _ ha))⟩

/-! ### General theorems -/

/-- The interval may be enlarged. -/
theorem HasDGR.mono {I J N M : Nat} (h : HasDGR I J N) (hM : N ≤ M) : HasDGR I J M :=
  match h with
  | ⟨R, h⟩ => ⟨R, ⟨h.count, h.size, h.nodup, h.lower,
      fun r hr x hx => Nat.le_trans (h.upper r hr x hx) hM, h.sidon, h.disj⟩⟩

/-- Joining two families. -/
theorem HasDGR.add {I I' J N N' : Nat} (h : HasDGR I J N) (h' : HasDGR I' J N') :
    HasDGR (I + I') J (N + N') := by
  match h, h' with
  | ⟨R, h⟩, ⟨S, hS⟩ =>
    have hu := hS.up N
    refine ⟨app R (mp (mp (· + N)) S), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [len_app, h.count, hu.count]
    · intro r hr
      match mem_app hr with
      | .inl a => exact h.size r a
      | .inr a => exact hu.size r a
    · intro r hr
      match mem_app hr with
      | .inl a => exact h.nodup r a
      | .inr a => exact hu.nodup r a
    · intro r hr
      match mem_app hr with
      | .inl a => exact h.lower r a
      | .inr a => exact hu.lower r a
    · intro r hr x hx
      match mem_app hr with
      | .inl a => exact Nat.le_trans (h.upper r a x hx) (Nat.le_add_right _ _)
      | .inr a => exact Nat.le_trans (hu.upper r a x hx) (Nat.le_of_eq (Nat.add_comm _ _))
    · intro r hr
      match mem_app hr with
      | .inl a => exact h.sidon r a
      | .inr a => exact hu.sidon r a
    · exact pd_app h.disj hu.disj (fun r hr s hs x hx hx' =>
        Nat.not_succ_le_self N (Nat.le_trans (up_gt N hS s hs x hx') (h.upper r hr x hx)))

/-! ### The counting bound -/

theorem eq_or_ne (a b : Nat) : a = b ∨ a ≠ b := match Nat.decEq a b with
  | .isTrue h => .inl h
  | .isFalse h => .inr h

/-- Remove one copy of `y`. -/
def del (y : Nat) : List Nat → List Nat
  | [] => []
  | x :: l => match Nat.decEq x y with
    | .isTrue _ => l
    | .isFalse _ => x :: del y l

theorem mem_del {y z : Nat} : ∀ {l : List Nat}, z ∈ del y l → z ∈ l
  | [], h => h
  | x :: l, h => by
    unfold del at h
    match Nat.decEq x y, h with
    | .isTrue _, h => exact .tail _ h
    | .isFalse _, .head _ => exact .head _
    | .isFalse _, .tail _ h => exact .tail _ (mem_del h)

theorem distinct_del {y : Nat} : ∀ {l : List Nat}, Distinct l → Distinct (del y l) ∧ ¬ (y ∈ del y l)
  | [], _ => ⟨trivial, fun h => nomatch h⟩
  | x :: l, ⟨h1, h2⟩ => by
    unfold del
    match Nat.decEq x y with
    | .isTrue e => exact ⟨h2, e ▸ h1⟩
    | .isFalse e =>
      have ih := distinct_del (y := y) h2
      exact ⟨⟨fun h => h1 (mem_del h), ih.1⟩, fun h => match h with
        | .head _ => e rfl
        | .tail _ h => ih.2 h⟩

theorem len_del {y : Nat} : ∀ {l : List Nat}, l.length ≤ (del y l).length + 1
  | [] => Nat.zero_le _
  | x :: l => by
    unfold del
    match Nat.decEq x y with
    | .isTrue _ => exact Nat.le_refl _
    | .isFalse _ => exact Nat.succ_le_succ (len_del (l := l))

/-- Pigeonhole principle: `{1,…,N}` has at most `N` different members. -/
theorem len_le : ∀ (N : Nat) (l : List Nat), Distinct l → (∀ x, x ∈ l → 1 ≤ x) →
    (∀ x, x ∈ l → x ≤ N) → l.length ≤ N
  | 0, [], _, _, _ => Nat.le_refl 0
  | 0, x :: _, _, h1, h2 => absurd (Nat.le_trans (h1 x (.head _)) (h2 x (.head _))) (Nat.not_succ_le_self 0)
  | N + 1, l, hd, h1, h2 => by
    have hd' := distinct_del (y := N + 1) hd
    have := len_le N (del (N + 1) l) hd'.1 (fun x hx => h1 x (mem_del hx)) (fun x hx => by
      have a := h2 x (mem_del hx)
      match eq_or_ne x (N + 1) with
      | .inl e => exact absurd (e ▸ hx) hd'.2
      | .inr e => exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne a e))
    exact Nat.le_trans len_del (Nat.succ_le_succ this)

/-- The marks of all rulers in one list. -/
def flat : List (List Nat) → List Nat
  | [] => []
  | r :: R => app r (flat R)

theorem mem_flat {x : Nat} : ∀ {R : List (List Nat)}, x ∈ flat R → ∃ r, r ∈ R ∧ x ∈ r
  | r :: _, h => match mem_app h with
    | .inl a => ⟨r, .head _, a⟩
    | .inr a => match mem_flat a with
      | ⟨s, hs, b⟩ => ⟨s, .tail _ hs, b⟩

theorem distinct_app : ∀ {l m : List Nat}, Distinct l → Distinct m → (∀ x, x ∈ l → ¬ (x ∈ m)) →
    Distinct (app l m)
  | [], _, _, h, _ => h
  | x :: _, _, ⟨a, b⟩, h, hd => ⟨fun h' => match mem_app h' with
      | .inl c => a c
      | .inr c => hd x (.head _) c, distinct_app b h (fun y hy => hd y (.tail _ hy))⟩

theorem distinct_flat : ∀ {R : List (List Nat)}, (∀ r, r ∈ R → Distinct r) → PairDisj R → Distinct (flat R)
  | [], _, _ => trivial
  | r :: _, h, ⟨a, b⟩ => distinct_app (h r (.head _)) (distinct_flat (fun s hs => h s (.tail _ hs)) b)
      (fun x hx hx' => match mem_flat hx' with
        | ⟨s, hs, c⟩ => a s hs x hx c)

theorem len_flat {J : Nat} : ∀ {R : List (List Nat)}, (∀ r, r ∈ R → r.length = J) →
    (flat R).length = R.length * J
  | [], _ => (Nat.zero_mul J).symm
  | r :: R, h => by
    show (app r (flat R)).length = (R.length + 1) * J
    rw [len_app, h r (.head _), len_flat (fun s hs => h s (.tail _ hs)), Nat.succ_mul]
    exact Nat.add_comm _ _

/-- The counting bound `I·J ≤ N`, for all `I`, `J`, `N`. -/
theorem HasDGR.count_le {I J N : Nat} (h : HasDGR I J N) : I * J ≤ N := by
  match h with
  | ⟨R, h⟩ =>
    have e : (flat R).length = I * J := by rw [len_flat h.size, h.count]
    rw [← e]
    exact len_le N (flat R) (distinct_flat h.nodup h.disj)
      (fun x hx => match mem_flat hx with | ⟨r, hr, a⟩ => h.lower r hr x a)
      (fun x hx => match mem_flat hx with | ⟨r, hr, a⟩ => h.upper r hr x a)

/-- If a partition exists then the value is exactly `I·J`. -/
theorem IsH.regular {I J : Nat} (hI : 0 < I) (hJ : 0 < J) (h : HasDGR I J (I * J)) : IsH I J (I * J) :=
  ⟨Nat.mul_pos hI hJ, h, fun _ _ hM h' => Nat.not_le_of_gt hM h'.count_le⟩

/-- A family in `[1,N]` and none in `[1,N-1]` determine the value. -/
theorem IsH.of_gap {I J N : Nat} (h : HasDGR I J (N + 1)) (hn : ¬ HasDGR I J N) : IsH I J (N + 1) :=
  ⟨Nat.succ_pos N, h, fun _ _ hM h' => hn (h'.mono (Nat.le_of_lt_succ hM))⟩

/-- The value is unique. -/
theorem IsH.unique {I J N M : Nat} (h : IsH I J N) (h' : IsH I J M) : N = M := by
  match Nat.lt_or_ge N M with
  | .inl a => exact absurd h.2.1 (h'.2.2 N h.1 a)
  | .inr a => match Nat.lt_or_ge M N with
    | .inl b => exact absurd h'.2.1 (h.2.2 M h'.1 b)
    | .inr b => exact Nat.le_antisymm b a

/-! ### Removing one ruler and one unit -/

theorem mem_or (x : Nat) : ∀ l : List Nat, x ∈ l ∨ ¬ (x ∈ l)
  | [] => .inr (fun h => nomatch h)
  | y :: l => match eq_or_ne x y with
    | .inl e => .inl (e ▸ .head _)
    | .inr e => match mem_or x l with
      | .inl h => .inl (.tail _ h)
      | .inr h => .inr (fun h' => match h' with
        | .head _ => e rfl
        | .tail _ a => h a)

/-- Remove one ruler, including the one that contains the mark 1 if there is one. -/
theorem drop_one : ∀ (r : List Nat) (R : List (List Nat)), PairDisj (r :: R) →
    ∃ S : List (List Nat), S.length = R.length ∧ PairDisj S ∧ (∀ s, s ∈ S → s ∈ r :: R) ∧
      ∀ s, s ∈ S → ¬ (1 ∈ s)
  | _, [], _ => ⟨[], rfl, trivial, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | r, r' :: R, h => match mem_or 1 r with
    | .inl a => ⟨r' :: R, rfl, h.2, fun _ hs => .tail _ hs, fun s hs h1 => h.1 s hs 1 a h1⟩
    | .inr a => match drop_one r' R h.2 with
      | ⟨S, e, p, q, t⟩ => ⟨r :: S, congrArg (· + 1) e, ⟨fun s hs => h.1 s (q s hs), p⟩,
          fun s hs => match hs with
            | .head _ => .head _
            | .tail _ b => .tail _ (q s b),
          fun s hs => match hs with
            | .head _ => a
            | .tail _ b => t s b⟩

theorem dn_inj {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x - 1 = y - 1) : x = y := by
  rw [← sub_add_cancel hx, ← sub_add_cancel hy, h]

theorem sidon_dn {r : List Nat} (h1 : ∀ x, x ∈ r → 1 ≤ x) (h : Sidon r) : Sidon (mp (· - 1) r) := by
  intro a ha b hb c hc d hd e
  match mem_mp ha, mem_mp hb, mem_mp hc, mem_mp hd with
  | ⟨a', ha', ea⟩, ⟨b', hb', eb⟩, ⟨c', hc', ec⟩, ⟨d', hd', ed⟩ =>
    subst ea eb ec ed
    have p : ∀ {u v : Nat}, 1 ≤ u → 1 ≤ v → u + v = (u - 1) + (v - 1) + 2 := by
      intro u v hu hv
      have e1 := sub_add_cancel hu
      have e2 := sub_add_cancel hv
      generalize u - 1 = s at e1 ⊢
      generalize v - 1 = t at e2 ⊢
      rw [← e1, ← e2]; nring [s, t]
    have e' : a' + b' = c' + d' := by
      rw [p (h1 a' ha') (h1 b' hb'), p (h1 c' hc') (h1 d' hd')]; exact congrArg (· + 2) e
    match h a' ha' b' hb' c' hc' d' hd' e' with
    | .inl ⟨p, q⟩ => exact .inl ⟨congrArg (· - 1) p, congrArg (· - 1) q⟩
    | .inr ⟨p, q⟩ => exact .inr ⟨congrArg (· - 1) p, congrArg (· - 1) q⟩

/-- With one ruler less the interval can be shortened by one (`J ≥ 1`). -/
theorem HasDGR.drop {I J N : Nat} (h : HasDGR (I + 1) J (N + 1)) : HasDGR I J N := by
  match h with
  | ⟨[], h⟩ => exact absurd h.count (fun e => nomatch e)
  | ⟨r :: R, h⟩ =>
    match drop_one r R h.disj with
    | ⟨S, e, p, q, t⟩ =>
      have two : ∀ s, s ∈ S → ∀ x, x ∈ s → 2 ≤ x := fun s hs x hx =>
        Nat.lt_of_le_of_ne (h.lower s (q s hs) x hx) (fun e => t s hs (e ▸ hx))
      have one : ∀ s, s ∈ S → ∀ x, x ∈ s → 1 ≤ x := fun s hs x hx => h.lower s (q s hs) x hx
      refine ⟨mp (mp (· - 1)) S, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [len_mp, e]; exact Nat.succ.inj h.count
      · intro r hr
        match mem_mp hr with
        | ⟨s, hs, e⟩ => rw [e, len_mp]; exact h.size s (q s hs)
      · intro r hr
        match mem_mp hr with
        | ⟨s, hs, e⟩ =>
          rw [e]; exact distinct_mp (fun x hx y hy => dn_inj (one s hs x hx) (one s hs y hy)) (h.nodup s (q s hs))
      · intro r hr x hx
        match mem_mp hr with
        | ⟨s, hs, e⟩ =>
          rw [e] at hx
          match mem_mp hx with
          | ⟨y, hy, e'⟩ => rw [e']; exact Nat.pred_le_pred (two s hs y hy)
      · intro r hr x hx
        match mem_mp hr with
        | ⟨s, hs, e⟩ =>
          rw [e] at hx
          match mem_mp hx with
          | ⟨y, hy, e'⟩ => rw [e']; exact Nat.pred_le_pred (h.upper s (q s hs) y hy)
      · intro r hr
        match mem_mp hr with
        | ⟨s, hs, e⟩ => rw [e]; exact sidon_dn (one s hs) (h.sidon s (q s hs))
      · exact pd_mp (fun a ha b hb x hx y hy => dn_inj (one a ha x hx) (one b hb y hy)) p

/-- Strict monotonicity `H(I, J) + 1 ≤ H(I+1, J)` for `I, J ≥ 1`. -/
theorem IsH.strict {I J N M : Nat} (hI : 0 < I) (hJ : 0 < J) (h : IsH I J N) (h' : IsH (I + 1) J M) :
    N + 1 ≤ M := by
  match M, h' with
  | 0, h' => exact absurd h'.1 (Nat.lt_irrefl 0)
  | 1, h' => exact absurd (Nat.le_trans (Nat.mul_pos hI hJ) h'.2.1.drop.count_le) (Nat.not_succ_le_self 0)
  | M + 2, h' => match Nat.lt_or_ge (M + 1) N with
    | .inl b => exact absurd h'.2.1.drop (h.2.2 (M + 1) (Nat.succ_pos M) b)
    | .inr b => exact Nat.succ_le_succ b

/-- Transfer of lower bounds: no family for `N` implies no family with one more ruler for `N+1`. -/
theorem no_succ {I J N : Nat} (h : ¬ HasDGR I J N) : ¬ HasDGR (I + 1) J (N + 1) := fun h' => h h'.drop

/-- The transfer of lower bounds applied `k` times. -/
theorem no_add {I J N : Nat} (h : ¬ HasDGR I J N) : ∀ k, ¬ HasDGR (I + k) J (N + k)
  | 0 => h
  | k + 1 => no_succ (no_add h k)

theorem lt_of_add_lt_add_left {a k n : Nat} (h : a + k < a + n) : k < n := by
  have h' : (k + 1) + a ≤ n + a := by lin [a, k, n] using h
  exact le_of_add_le_add_right a h'

/-! ### From partitions for small `I` to all `I ≥ I₀` -/

/-- Partitions for `I₀ ≤ i < 2·I₀` give partitions for all `I ≥ I₀`. -/
theorem regular_all {J I₀ : Nat} (h0 : 0 < I₀)
    (h : ∀ i, I₀ ≤ i → i < I₀ + I₀ → HasDGR i J (i * J)) :
    ∀ (n I : Nat), I ≤ n → I₀ ≤ I → HasDGR I J (I * J)
  | 0, _, a, b => absurd (Nat.le_trans h0 (Nat.le_trans b a)) (Nat.not_succ_le_self 0)
  | n + 1, I, a, b => match Nat.lt_or_ge I (I₀ + I₀) with
    | .inl c => h I b c
    | .inr c => by
      match Nat.le.dest c with
      | ⟨k, e⟩ =>
        have e1 : I = (I₀ + k) + I₀ := by rw [← e]; exact Nat.add_right_comm _ _ _
        have h1 : I₀ + k ≤ n := by
          have : (I₀ + k) + I₀ ≤ n + 1 := e1 ▸ a
          exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left h0 _) this)
        have h2 := (regular_all h0 h n (I₀ + k) h1 (Nat.le_add_right _ _)).add
          (h I₀ (Nat.le_refl _) (Nat.add_lt_add_left h0 I₀))
        rw [e1, add_mul]; exact h2

/-- Then `H(I, J) = I·J` for all `I ≥ I₀`. -/
theorem isH_all {J I₀ : Nat} (hJ : 0 < J) (h0 : 0 < I₀)
    (h : ∀ i, I₀ ≤ i → i < I₀ + I₀ → HasDGR i J (i * J)) (I : Nat) (hI : I₀ ≤ I) : IsH I J (I * J) :=
  IsH.regular (Nat.le_trans h0 hI) hJ (regular_all h0 h I I (Nat.le_refl _) hI)

end DisjointGolomb
