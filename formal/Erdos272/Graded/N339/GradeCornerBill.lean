module

public import Erdos272.Graded.N339.GradeCornerBox
import all Erdos272.Graded.N400.GradeInvoice

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}
open FirstSparseCut20258 CenterFill ProgressionLengths20258
variable {m s h g z k w : ℕ} {T : Finset ℤ} {x : ℤ} {G : Finset (Finset ℤ)}

def refund (n k m h r g z d : ℕ) :=
  let b := cell n r g
  let old := missing n k m h z d*b/allowance n
  if 2*trim r d≤(n-1)/d+2 ∧ trim r d*d≤n then
    max old (rate n h d*(4*b*tail ((n-1)/d) k+4*z-box n m r g z d))
  else old

def amount (n k m h r g z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => amount n k m h r g z i+refund n k m h r g z (i+2)

theorem discount (hi : n≤399) (size : 2*r<n)
    (law : Legal (Ground n) F) (cut : Cut n F m x T) (cov : Covered n r F)
    (hg : 0<g) (cheap : 2*m≤cell n r g) (pos : 0<d)
    (sub : G⊆F) (obs : mass F≤z) (k h : ℕ) :
    refund n k m h r g z d≤4*cell n r g*saved G n k h d+4*h*(z-mass F) := by
  let b := cell n r g
  have le : b≤allowance n := by
    have := Nat.div_le_self (n-2*r-1) g
    unfold b cell allowance
    split_ifs <;> omega
  have old : missing n k m h z d*b/allowance n≤
      4*b*saved G n k h d+4*h*(z-mass F) := by
    have paid := GradeBlank.difference (by omega : n≤720) law cut sub pos obs k h
    apply Nat.div_le_of_le_mul
    linarith only [Nat.mul_le_mul_right b paid,Nat.mul_le_mul_left (4*h*(z-mass F)) le]
  unfold refund
  dsimp only
  split
  swap
  · exact old
  rename_i fits
  apply max_le old
  let t := tail ((n-1)/d) k
  let A := (StepAP F d).card
  let u := t-(StepAP G d).card
  have inc : (StepAP G d).card≤A := Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have grid : t≤A+u := by unfold u; omega
  have cost : 4*b*A+4*mass F≤box n m r g z d :=
    weighted hi size law cut cov hg cheap pos fits.1 fits.2 obs
  have pay : 4*b*t+4*z-box n m r g z d≤4*b*u+4*(z-mass F) := by
    have price := Nat.mul_le_mul_left (4*b) grid
    rw [Nat.mul_add] at price
    omega
  have rate_le : rate n h d≤h := by
    unfold rate; split_ifs <;> first | exact Nat.sub_le .. | exact Nat.zero_le _ | exact le_rfl
  change rate n h d*(4*b*t+4*z-box n m r g z d)≤4*b*(rate n h d*u)+4*h*(z-mass F)
  linarith only [Nat.mul_le_mul_left (rate n h d) pay,Nat.mul_le_mul_right (z-mass F) rate_le]

theorem balance (hi : n≤399) (size : 2*r<n)
    (law : Legal (Ground n) F) (cut : Cut n F m x T) (cov : Covered n r F)
    (hg : 0<g) (cheap : 2*m≤cell n r g)
    (sub : G⊆F) (obs : mass F≤z) (len : s+2≤n)
    (paid : s*h≤cell n r g*w) (k : ℕ) :
    amount n k m h r g z s/(4*cell n r g)≤
      (∑ d∈Finset.Icc 1 (n-1),saved G n k h d)+w*(z-mass F) := by
  have all (i : ℕ) : amount n k m h r g z i≤
      4*cell n r g*(∑ d∈Finset.Icc 2 (i+1),saved G n k h d)+4*(i*h)*(z-mass F) := by
    induction i with
    | zero => simp [amount]
    | succ i ih =>
      have add := discount hi size law cut cov hg cheap (by omega : 0 < i+2) sub obs k h
      rw [amount,Finset.sum_Icc_succ_top (by omega : 2≤ i+1+1)]
      linarith only [ih,add]
  have bigger := Finset.sum_le_sum_of_subset
    (Finset.Icc_subset_Icc (by decide : 1≤2) (by omega : s+1≤n-1)) (f:=saved G n k h)
  have pb : 0<4*cell n r g := by
    apply Nat.mul_pos (by decide)
    unfold cell
    exact Nat.add_pos_right _ (Nat.succ_pos _)
  apply Nat.le_of_mul_le_mul_left _ pb
  linarith only [all s, Nat.mul_le_mul_left (4*cell n r g) bigger,
    Nat.mul_le_mul_right (z-mass F) paid, Nat.div_mul_le_self (amount n k m h r g z s) (4*cell n r g)]

end JSP233.GradeCorner
