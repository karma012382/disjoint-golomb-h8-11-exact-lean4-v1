import DisjointGolomb.Foundations.Bits

set_option autoImplicit false
set_option genInjectivity false
set_option genCtorIdx false

/-!
  Definitions of the exhaustive enumerator `en` of Golomb rulers with first mark 1 and of the search `noW` in
  the order of weights.  `Nat.add` and similar functions are called directly to keep the kernel computation short.
-/

namespace DisjointGolomb

/-- Insert the differences between the new mark `x` and the earlier marks `ms` into the bit set `D`; `0` on a clash. -/
def dadd (x : Nat) : List Nat → Nat → Nat
  | [], D => D
  | m :: ms, D => cond (bit D (Nat.sub x m)) 0 (dadd x ms (Nat.add D (Nat.pow 2 (Nat.sub x m))))

/-- `z` for `0`, otherwise pass the evaluated number to `f`. -/
def onPos {α : Type} (z : α) (f : Nat → α) : Nat → α
  | 0 => z
  | n + 1 => f (Nat.succ n)

/-- Choose the next mark from `n, n-1, …, last+1`. -/
def scan (f : Nat → Nat → List (List Nat)) (ms : List Nat) (last D : Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => cond (Nat.ble (Nat.succ n) last) []
      (onPos (scan f ms last D n) (fun D' => app (f (Nat.succ n) D') (scan f ms last D n)) (dadd (Nat.succ n) ms D))

/-- `hs` : upper limits for the remaining marks.  The result lists the marks from the largest down. -/
def en : List Nat → List Nat → Nat → Nat → List (List Nat)
  | [], ms, _, _ => [ms]
  | h :: hs, ms, last, D => scan (fun x D' => en hs (x :: ms) x D') ms last D h

def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: a, y :: b => cond (Nat.beq x y) (eqL a b) false

def eqLL : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: a, y :: b => cond (eqL x y) (eqLL a b) false

end DisjointGolomb
