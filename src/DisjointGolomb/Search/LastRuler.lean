import DisjointGolomb.Search.Tables

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  Parts for larger cells: `dfs` looks for one ruler among the remaining marks, and `cutI` keeps only the rulers
  of weight at most `cut`.
-/

namespace DisjointGolomb

/-- Use up one of the remaining skips; nothing is left to examine at `0`. -/
def skp (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n

/-- No Golomb ruler can be chosen from the increasing list `av` (`sk` marks may be skipped). -/
def dfs : List Nat → List Nat → List Nat → Nat → Nat → Bool
  | [], [], _, _, _ => false
  | [], _ :: _, _, _, _ => false
  | _ :: _, [], _, _, _ => true
  | h :: hs, x :: av, ms, D, sk => cond (Nat.ble x h)
      (cond (onPos true (fun D' => dfs hs av (x :: ms) D' sk) (dadd x ms D)) (skp (dfs (h :: hs) av ms D) sk) false) true

theorem len_upH : ∀ {hs ys : List Nat}, UpH hs ys → ys.length = hs.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => congrArg (· + 1) (len_upH h.2)

theorem dfs_sound : ∀ (av hs ys ms : List Nat) (l D sk : Nat), dfs hs av ms D sk = true →
    av.length ≤ hs.length + sk → Inc l av → Inc l ys →
    (∀ y, y ∈ ys → y ∈ av) → UpH hs ys → InvD ms D ∨ (ms = [] ∧ D = 1) → Sidon (rv ys ms) → Distinct ms →
    (∀ m, m ∈ ms → m ≤ l) → False
  | [], [], _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => nomatch h
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => nomatch h
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, hu, _, _, _, _ => hu.elim
  | [], _ :: _, y :: _, _, _, _, _, _, _, _, _, hm, _, _, _, _, _ => nomatch hm y (.head _)
  | x :: av, h :: hs, y :: ys, ms, l, D, sk, hd, hlen, ha, hi, hm, hu, hI, hS, hdm, hml => by
    have hxy : x ≤ y := match mem_hd (hm y (.head _)) with
      | .inl e => Nat.le_of_eq e.symm
      | .inr e => Nat.le_of_lt (ha.2.lt y e)
    have hd' : cond (Nat.ble x h)
      (cond (onPos true (fun D' => dfs hs av (x :: ms) D' sk) (dadd x ms D)) (skp (dfs (h :: hs) av ms D) sk) false)
      true = true := hd
    rw [Nat.ble_eq_true_of_le (Nat.le_trans hxy hu.1)] at hd'
    have hd2 := cond_split hd'
    match eq_or_ne x y with
    | .inr e =>
      have hlt : x < y := Nat.lt_of_le_of_ne hxy e
      have hmem : ∀ z, z ∈ y :: ys → z ∈ av := fun z hz => by
        match mem_hd (hm z hz) with
        | .inr b => exact b
        | .inl b => match mem_hd hz with
          | .inl c => exact absurd (b.symm.trans c) e
          | .inr c => exact absurd (Nat.lt_trans hlt (hi.2.lt z c)) (by rw [b]; exact Nat.lt_irrefl x)
      match sk, hd2.2, hlen with
      | 0, _, hlen =>
        have h1 := len_sub (y :: ys) av hi.distinct hmem
        rw [len_upH hu] at h1
        exact Nat.not_succ_le_self _ (Nat.le_trans hlen h1)
      | sk + 1, hd3, hlen =>
        exact dfs_sound av (h :: hs) (y :: ys) ms x D sk hd3 (Nat.le_of_succ_le_succ hlen) ha.2 ⟨hlt, hi.2⟩ hmem hu hI hS hdm
          (fun m a => Nat.le_trans (hml m a) (Nat.le_of_lt ha.1))
    | .inl e =>
      subst e
      have hlt : ∀ m, m ∈ ms → m < x := fun m a => Nat.lt_of_le_of_lt (hml m a) hi.1
      have hS' : Sidon (x :: ms) := Sidon.sub (show Sidon (rv ys (x :: ms)) from hS) (fun z hz => mem_rv_r ys hz)
      have hI' : InvD (x :: ms) (dadd x ms D) := match hI with
        | .inl hI => dadd_ok hS' hlt ms D hdm (fun _ a => a) hI.1 (fun e he => (hI.2 e he).imp id .inl)
        | .inr ⟨a, b⟩ => by
          rw [a, b]
          exact ⟨Nat.succ_pos 0, fun e he => match InvD.start.2 e he with
            | .inl q => .inl q
            | .inr ⟨c, hc, d, hd, q⟩ => by
              have c1 : c = 1 := match mem_hd hc with
                | .inl w => w
                | .inr w => nomatch w
              have d1 : d = 1 := match mem_hd hd with
                | .inl w => w
                | .inr w => nomatch w
              rw [c1, d1] at q
              exact .inl (nadd_left_cancel (q.symm.trans (Nat.add_zero 1).symm))⟩
      have h1 : dfs hs av (x :: ms) (dadd x ms D) sk = true := by
        have := hd2.1
        rw [onPos_pos hI'.1] at this; exact this
      have hlen' : av.length ≤ hs.length + sk := by
        have : av.length + 1 ≤ hs.length + 1 + sk := hlen
        rw [Nat.succ_add] at this
        exact Nat.le_of_succ_le_succ this
      refine dfs_sound av hs ys (x :: ms) x _ sk h1 hlen' ha.2 hi.2 (fun z hz => ?_) hu.2 (.inl hI') hS
        ⟨fun a => Nat.lt_irrefl _ (hlt x a), hdm⟩ (fun m a => match mem_hd a with
          | .inl b => Nat.le_of_eq b
          | .inr b => Nat.le_of_lt (hlt m b))
      match mem_hd (hm z (.tail _ hz)) with
      | .inr b => exact b
      | .inl b => exact absurd (hi.2.lt z hz) (by rw [b]; exact Nat.lt_irrefl x)

/-- A Golomb ruler with `J` marks in `[1,N]`. -/
structure Gol (J N : Nat) (r : List Nat) : Prop where
  len : r.length = J
  dis : Distinct r
  lo : ∀ x, x ∈ r → 1 ≤ x
  up : ∀ x, x ∈ r → x ≤ N
  sid : Sidon r

/-! ### Data -/

/-- Keep the items of weight at most `cut`. -/
def cutI (cut : Nat) : List It → List It
  | [] => []
  | s :: L => cond (Nat.ble s.c cut) (s :: cutI cut L) (cutI cut L)

theorem mem_cutI {cut : Nat} {t : It} : ∀ {L : List It}, t ∈ L → t ∈ cutI cut L ∨ cut + 1 ≤ t.c
  | s :: L, h => by
    show t ∈ cond (Nat.ble s.c cut) (s :: cutI cut L) (cutI cut L) ∨ _
    match ble_true_or s.c cut, e : Nat.ble s.c cut with
    | _, true => match mem_cons_or h with
      | .inl a => exact .inl (a ▸ .head _)
      | .inr a => exact (mem_cutI a).imp (.tail _) id
    | _, false => match mem_cons_or h with
      | .inr a => exact mem_cutI a
      | .inl a =>
        refine .inr ?_
        match Nat.lt_or_ge cut t.c with
        | .inl b => exact b
        | .inr b => rw [a] at b; rw [Nat.ble_eq_true_of_le b] at e; exact nomatch e

theorem golS {gs : List Nat} {M N W : Nat} {L : List (List Nat)} (hL : Cov gs M L) (hN : N ≤ M) :
    ∀ R : List (List Nat), (∀ r, r ∈ R → Gol (gs.length + 1) N r) → PairDisj R →
      ∃ T : List It, T.length = R.length ∧ PW T ∧ ∀ t, t ∈ T → t ∈ items W N L ∧
        t.c = wsum W t.m ∧ Gol (gs.length + 1) N t.m ∧ ∃ r, r ∈ R ∧ ∀ x, x ∈ t.m → x ∈ r := by
  intro R hR hP
  match build (W := W) hL hN R (fun r h => (hR r h).len) (fun r h => (hR r h).dis) (fun r h => (hR r h).lo)
    (fun r h => (hR r h).up) (fun r h => (hR r h).sid) hP with
  | ⟨T, h1, h2, h3⟩ =>
    refine ⟨T, h1, h2, fun t ht => ?_⟩
    match h3 t ht with
    | ⟨a, _, c, d, l, r, hr, e⟩ =>
      exact ⟨a, d, ⟨l, c, fun x hx => (hR r hr).lo x (e x hx), fun x hx => (hR r hr).up x (e x hx),
        (hR r hr).sid.sub e⟩, r, hr, e⟩

theorem dgr_gol {I J N : Nat} {R : List (List Nat)} (h : IsDGR I J N R) : ∀ r, r ∈ R → Gol J N r := fun r hr =>
  ⟨h.size r hr, h.nodup r hr, h.lower r hr, h.upper r hr, h.sidon r hr⟩

end DisjointGolomb
