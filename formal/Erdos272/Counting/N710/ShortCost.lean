module

public import Erdos272.Counting.N724.FlankUniform

@[expose] public section
namespace JSP233.ShortCost
open FlankCost (bit nonprim)
open ReachCost (whole Good enrich split_cost)
open SpikeWeight (extra)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The left and right exterior lengths together are at most n-1-g. -/
def room (n g q p : ℕ) := min 10 ((n-1-g)/(g/q*p))

/-- With a prime reduced modulus only multiples of that prime remain
after the primitive positions have been accounted for. -/
def scale (q : ℕ) := if (q/2).Prime then q/2 else 1

def price (n g q u : ℕ) :=
  (if 2∣q then min (room n g q 2 / scale q) (2*nonprim (q/2)) else 0) +
  (if 3∣q then (if 2∣(g/q) then room n g q 3 else min (room n g q 3) (2*nonprim (q/3))) else 0) +
  (u-bit q 2-bit q 3)*room n g q 5

def fee (n g q u t : ℕ) := max (if ¬2∣(g/q) ∧ 2≤u then 5 else 0)
  (min (10*u) (price n g q u)-t)
def bill (n g : ℕ) := whole g g (fee n)

theorem growing (n : ℕ) : Good (fee n) := by
  intro g q a b le t
  have more : price n g q a≤price n g q b := Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.sub_le_sub_right le _) _)) _
  exact max_le_max (by split_ifs <;> omega)
    (Nat.sub_le_sub_right (min_le_min (Nat.mul_le_mul_left 10 le) more) _)

theorem monotone {a : ℕ} (le : a≤735) (g : ℕ) : bill a g≤FlankCost.bill g := by
  unfold bill FlankCost.bill whole
  apply Finset.sum_le_sum
  intro q _
  have small (p) : room a g q p≤FlankCost.room g q p := min_le_min_left _
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right le 1) g))
  have two := (Nat.div_le_self (room a g q 2) (scale q)).trans (small 2)
  unfold fee price FlankCost.fee FlankCost.price
  apply max_le_max le_rfl
  apply Nat.sub_le_sub_right
  apply min_le_min_left
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (small 5))
  apply Nat.add_le_add
  · split <;> first | exact le_rfl | exact min_le_min_right _ two
  split_ifs <;> first | exact le_rfl | exact small 3 | exact min_le_min_right _ (small 3)

#print axioms monotone
end
end JSP233.ShortCost
