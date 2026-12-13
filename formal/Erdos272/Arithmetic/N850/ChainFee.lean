module

public import Erdos272.Arithmetic.N900.ReachFee

@[expose] public section
namespace JSP233.ChainCost
open scoped BigOperators
open SpikeWeight (extra fits)
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

open ReachCost (whole)

def nonprim (d : ℕ) := ((Finset.Icc 1 5).filter fun i : ℕ => ¬Nat.Coprime i d).card
def room (g q p : ℕ) := min 10 ((948-g)/(g/q*p))
def bit (q p : ℕ) := if p∣q then 1 else 0

/-- Coarse steps use both exterior lengths together. For the smallest
prime, the distances coprime to q/2 are charged to distinct occupied sites. -/
def price (g q u : ℕ) :=
  (if 2∣q then min (room g q 2) (2*nonprim (q/2)) else 0) +
  (if 3∣q then room g q 3 else 0) + (u-bit q 2-bit q 3)*room g q 5

def fee (g q u t : ℕ) := max (if ¬2∣(g/q) ∧ 2≤u then 5 else 0)
  (min (10*u) (price g q u)-t)
def peaks : List (ℕ × ℕ) := [(120,33),(180,27),(60,23),(240,20),(360,14),(210,3),(90,2)]
def bill (g : ℕ) := whole g g fee

end
end JSP233.ChainCost
