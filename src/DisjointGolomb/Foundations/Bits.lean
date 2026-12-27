import DisjointGolomb.Foundations.Naturals
import DisjointGolomb.WitnessChecker

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  Bits of large numbers read with `Nat.shiftRight` and `Nat.mod` only (the definition of `Nat.land` brings in
  axioms).
-/

namespace DisjointGolomb

/-- Bit `e` of `D`. -/
def bit (D e : Nat) : Bool := Nat.beq (Nat.mod (Nat.shiftRight D e) 2) 1

theorem half_even (q : Nat) : (2 * q) / 2 = q := mul_div_self q (by decide)

theorem half_odd (q : Nat) : (2 * q + 1) / 2 = q := by
  match div_spec (2 * q + 1) 2 (by decide) with
  | ⟨_, hr, e⟩ => exact (quot_unique (Nat.lt_succ_self 1) hr e).symm

theorem mod_even (q : Nat) : (2 * q) % 2 = 0 := mod_unique (by decide) rfl
theorem mod_odd (q : Nat) : (2 * q + 1) % 2 = 1 := mod_unique (by decide) rfl

theorem two_split (n : Nat) : ∃ q, n = 2 * q ∨ n = 2 * q + 1 := by
  induction n with
  | zero => exact ⟨0, .inl rfl⟩
  | succ n ih => match ih with
    | ⟨q, .inl h⟩ => exact ⟨q, .inr (by rw [h])⟩
    | ⟨q, .inr h⟩ => exact ⟨q + 1, .inl (by rw [h]; rfl)⟩

theorem shr_in (n : Nat) : ∀ e, Nat.shiftRight n (e + 1) = Nat.shiftRight (n / 2) e
  | 0 => rfl
  | e + 1 => congrArg (fun z => z / 2) (shr_in n e)

theorem bit_succ (n e : Nat) : bit n (e + 1) = bit (n / 2) e := by unfold bit; rw [shr_in]

theorem bit_even (q : Nat) : bit (2 * q) 0 = false := by
  show Nat.beq ((2 * q) % 2) 1 = false
  rw [mod_even]; rfl
theorem bit_odd (q : Nat) : bit (2 * q + 1) 0 = true := by
  show Nat.beq ((2 * q + 1) % 2) 1 = true
  rw [mod_odd]; rfl

theorem bit_zero : ∀ e, bit 0 e = false
  | 0 => rfl
  | e + 1 => by rw [bit_succ]; exact bit_zero e

theorem two_pow_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Adding `2^k` at an empty position sets exactly that bit. -/
theorem bit_add : ∀ (k e D : Nat), bit D k = false → bit (D + 2 ^ k) e = true → e = k ∨ bit D e = true
  | 0, e, D, h, h1 => by
    match two_split D with
    | ⟨q, .inr a⟩ => rw [a, bit_odd] at h; exact nomatch h
    | ⟨q, .inl a⟩ =>
      cases e with
      | zero => exact .inl rfl
      | succ e =>
        rw [a] at h1 ⊢
        rw [bit_succ] at h1 ⊢
        rw [show 2 * q + 2 ^ 0 = 2 * q + 1 from rfl, half_odd] at h1
        rw [half_even]; exact .inr h1
  | k + 1, e, D, h, h1 => by
    match two_split D with
    | ⟨q, .inl a⟩ =>
      rw [a] at h h1 ⊢
      rw [bit_succ, half_even] at h
      rw [two_pow_succ, ← Nat.left_distrib] at h1
      cases e with
      | zero => rw [bit_even] at h1; exact nomatch h1
      | succ e =>
        rw [bit_succ, half_even] at h1 ⊢
        exact (bit_add k e q h h1).imp (congrArg (· + 1)) id
    | ⟨q, .inr a⟩ =>
      rw [a] at h h1 ⊢
      rw [bit_succ, half_odd] at h
      rw [two_pow_succ, Nat.add_right_comm, ← Nat.left_distrib] at h1
      cases e with
      | zero => exact .inr (bit_odd q)
      | succ e =>
        rw [bit_succ, half_odd] at h1 ⊢
        exact (bit_add k e q h h1).imp (congrArg (· + 1)) id

end DisjointGolomb
