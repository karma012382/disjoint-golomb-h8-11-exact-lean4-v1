import DisjointGolomb.GeneralTheorems

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  The witness checker, a Boolean computation, and its soundness: `chk I J N R = true → HasDGR I J N`.
-/

namespace DisjointGolomb

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: l => cond (p x) (allB p l) false

def neB (a b : Nat) : Bool := cond (Nat.beq a b) false true

/-- Going down from the last mark: `x+b ≠ c+d` for `b ∈ x::t` and `c, d ∈ t`. -/
def sidB : List Nat → Bool
  | [] => true
  | x :: t => cond (allB (fun c => allB (fun d => allB (fun b => neB (x + b) (c + d)) (x :: t)) t) t) (sidB t) false

def distB : List Nat → Bool
  | [] => true
  | x :: t => cond (allB (fun y => neB x y) t) (distB t) false

def disjB (r s : List Nat) : Bool := allB (fun x => allB (fun y => neB x y) s) r

def pdB : List (List Nat) → Bool
  | [] => true
  | r :: R => cond (allB (fun s => disjB r s) R) (pdB R) false

def rowB (J N : Nat) (r : List Nat) : Bool :=
  cond (Nat.beq r.length J) (cond (allB (fun x => cond (Nat.ble 1 x) (Nat.ble x N) false) r)
    (cond (distB r) (sidB r) false) false) false

/-- The witness checker. -/
def chk (I J N : Nat) (R : List (List Nat)) : Bool :=
  cond (Nat.beq R.length I) (cond (allB (rowB J N) R) (pdB R) false) false

theorem cond_split {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h (fun e => nomatch e)

theorem allB_mem {α : Type} {p : α → Bool} : ∀ {l : List α}, allB p l = true → ∀ x, x ∈ l → p x = true
  | _ :: _, h, _, .head _ => (cond_split h).1
  | _ :: _, h, _, .tail _ hx => allB_mem (cond_split h).2 _ hx

theorem neB_ne {a b : Nat} (h : neB a b = true) : a ≠ b := by
  intro e
  subst e
  have : Nat.beq a a = true := by
    induction a with
    | zero => rfl
    | succ n ih => exact ih (by unfold neB at h ⊢; exact h)
  unfold neB at h
  rw [this] at h
  exact nomatch h

theorem distB_ok : ∀ {l : List Nat}, distB l = true → Distinct l
  | [], _ => trivial
  | _ :: _, h => ⟨fun hx => neB_ne (allB_mem (cond_split h).1 _ hx) rfl, distB_ok (cond_split h).2⟩

theorem mem_hd {a x : Nat} {t : List Nat} (h : a ∈ x :: t) : a = x ∨ a ∈ t := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem sidB_ok : ∀ {l : List Nat}, sidB l = true → Sidon l
  | [], _ => fun _ h => nomatch h
  | x :: t, h => by
    have key : ∀ b, b ∈ x :: t → ∀ c, c ∈ t → ∀ d, d ∈ t → x + b ≠ c + d := fun b hb c hc d hd =>
      neB_ne (allB_mem (allB_mem (allB_mem (cond_split h).1 c hc) d hd) b hb)
    have ih := sidB_ok (cond_split h).2
    intro a ha b hb c hc d hd e
    match mem_hd ha, mem_hd hb, mem_hd hc, mem_hd hd with
    | .inl p, _, .inl r, _ =>
      rw [p, r] at e; exact .inl ⟨p.trans r.symm, add_left_cancel e⟩
    | .inl p, _, .inr _, .inl s =>
      rw [p, s] at e; exact .inr ⟨p.trans s.symm, add_left_cancel (e.trans (Nat.add_comm _ _))⟩
    | .inl p, _, .inr hc, .inr hd => rw [p] at e; exact absurd e (key b hb c hc d hd)
    | .inr _, .inl q, .inl r, _ =>
      rw [q, r] at e; exact .inr ⟨add_left_cancel ((Nat.add_comm _ _).trans e), q.trans r.symm⟩
    | .inr _, .inl q, .inr _, .inl s => rw [q, s] at e; exact .inl ⟨add_right_cancel e, q.trans s.symm⟩
    | .inr _, .inl q, .inr hc, .inr hd =>
      rw [q] at e; exact absurd ((Nat.add_comm _ _).trans e) (key a ha c hc d hd)
    | .inr ha, .inr hb, .inl r, _ => rw [r] at e; exact absurd e.symm (key d hd a ha b hb)
    | .inr ha, .inr hb, .inr _, .inl s =>
      rw [s] at e; exact absurd ((Nat.add_comm _ _).trans e.symm) (key c hc a ha b hb)
    | .inr ha, .inr hb, .inr hc, .inr hd => exact ih a ha b hb c hc d hd e

theorem disjB_ok {r s : List Nat} (h : disjB r s = true) : Disj r s := fun x hx hx' =>
  neB_ne (allB_mem (allB_mem h x hx) x hx') rfl

theorem pdB_ok : ∀ {R : List (List Nat)}, pdB R = true → PairDisj R
  | [], _ => trivial
  | _ :: _, h => ⟨fun s hs => disjB_ok (allB_mem (cond_split h).1 s hs), pdB_ok (cond_split h).2⟩

theorem chk_ok {I J N : Nat} {R : List (List Nat)} (h : chk I J N R = true) : IsDGR I J N R := by
  have h1 := cond_split h
  have h2 := cond_split h1.2
  have row : ∀ r, r ∈ R → rowB J N r = true := allB_mem h2.1
  have ab : ∀ r, r ∈ R → ∀ x, x ∈ r → Nat.ble 1 x = true ∧ Nat.ble x N = true := fun r hr x hx =>
    cond_split (allB_mem (cond_split (cond_split (row r hr)).2).1 x hx)
  exact ⟨Nat.eq_of_beq_eq_true h1.1, fun r hr => Nat.eq_of_beq_eq_true (cond_split (row r hr)).1,
    fun r hr => distB_ok (cond_split (cond_split (cond_split (row r hr)).2).2).1,
    fun r hr x hx => Nat.le_of_ble_eq_true (ab r hr x hx).1,
    fun r hr x hx => Nat.le_of_ble_eq_true (ab r hr x hx).2,
    fun r hr => sidB_ok (cond_split (cond_split (cond_split (row r hr)).2).2).2, pdB_ok h2.2⟩

theorem chk_has {I J N : Nat} (R : List (List Nat)) (h : chk I J N R = true) : HasDGR I J N := ⟨R, chk_ok h⟩

end DisjointGolomb
