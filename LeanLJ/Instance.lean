import Mathlib
namespace LeanLJ

class HasSqrt (α : Type) where
  sqrt : α → α

instance : HasSqrt Float where
  sqrt := Float.sqrt

instance : HasSqrt ℕ where
  sqrt := Nat.sqrt

instance : HasSqrt ℤ where
  sqrt := Int.sqrt

instance : HasSqrt ℚ where
  sqrt := Rat.sqrt

noncomputable instance : HasSqrt ℝ where
  sqrt := Real.sqrt

class HasRound (α : Type) where
  pround : α → α

instance : HasRound Float where
  pround := Float.round

instance : HasRound Int where
  pround x := x

class RealLike (α : Type) extends HasRound α, HasSqrt α,
    Add α, Sub α, Mul α, Div α, Neg α, Zero α, One α, NatCast α, IntCast α,
    Pow α ℕ, LE α, LT α where
  [decidableLE : DecidableLE α]
  [decidableLT : DecidableLT α]

attribute [implicit_reducible, instance] RealLike.decidableLE RealLike.decidableLT

-- Helper functions for comparison that return Bool
def compLe {α : Type} [RealLike α] (a b : α) : Bool :=
  a ≤ b

def compLt {α : Type} [RealLike α] (a b : α) : Bool :=
  a < b

-- Float instance
instance : RealLike Float where
  pow := fun x n =>
    let rec go (x : Float) (n : Nat) : Float :=
      match n with
      | 0 => 1.0
      | k + 1 => x * go x k
    go x n
  natCast n := Float.ofNat n
  intCast n := Float.ofInt n

-- Int instance (for completeness)
instance : RealLike Int where

/-
instance {α : Type} [ComputableReal α] : LE α where
  le a b := ComputableReal.le a b -/

end LeanLJ
