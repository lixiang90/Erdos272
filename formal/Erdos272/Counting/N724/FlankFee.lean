module

public import Erdos272.Arithmetic.N900.ReachFee

@[expose] public section
namespace JSP233.FlankCost
open scoped BigOperators
open SpikeWeight (extra fits)
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

open ReachCost (whole)

def nonprim (d : ℕ) := ((Finset.Icc 1 5).filter fun i : ℕ => ¬Nat.Coprime i d).card
def room (g q p : ℕ) := min 10 ((734-g)/(g/q*p))
def bit (q p : ℕ) := if p∣q then 1 else 0

/-- Coarse steps use both exterior lengths together. Even gcd labels
pay for step 2h and odd labels for step 3h. -/
def price (g q u : ℕ) :=
  (if 2∣q then min (room g q 2) (2*nonprim (q/2)) else 0) +
  (if 3∣q then (if 2∣(g/q) then room g q 3 else min (room g q 3) (2*nonprim (q/3))) else 0) + (u-bit q 2-bit q 3)*room g q 5

def fee (g q u t : ℕ) := max (if ¬2∣(g/q) ∧ 2≤u then 5 else 0)
  (min (10*u) (price g q u)-t)
def peaks : List (ℕ × ℕ) := [(120,40),(60,25),(240,24),(180,22),(360,6),(168,2)]
def bill (g : ℕ) := whole g g fee

end
end JSP233.FlankCost
