module

public import Erdos272.Counting.N1000.VisibleMarks
public import Erdos272.Certificates.N2000.SplitCredit
public import Erdos272.Counting.N1050.CrowdedMass

@[expose] public section
namespace JSP233.VisibleWindow
open StarCompletion APClasses88404 StrideWindow ConcentratedPopulation20258
open CoverWindow (zone zone_sub zone_segment zone_area outside)
open scoped Classical BigOperators
set_option autoImplicit false

open SplitWindow (firstDen nextDen price base discount)
def credit (a k r w : ℕ) := price ((100+r)*w) (firstDen a k)+price (100*w) (nextDen a k)

def spent (n a k top r w : ℕ) :=
  w*total n a k top r ((n-1)/a) +
  base n ((n-1)/a) ((100+r)*w) (firstDen a k)+base n (second n a k) (100*w) (nextDen a k)

private theorem linear {n : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F) (D w r : ℕ) :
    w*(n*D)+price w r*(StepAP F 1).card ≤ base n D w r +
      w*(∑ x∈Ground n, if 0<r then D-(n-(zone F x).card)/r else 0) := by
  by_cases pos : 0<r
  swap
  · simp [price,base,show r=0 by omega]
  have point (x) (hx : x∈Ground n) :
      D*r+(zone F x).card≤n+(if 0<r then D-(n-(zone F x).card)/r else 0)*r := by
    rw [ite_eq_left pos]
    have b := (Finset.card_le_card (zone_sub law hx)).trans_eq (ground_card n)
    have cut := Nat.div_mul_le_self (n-(zone F x).card) r
    have hh := Nat.mul_le_mul_right r (show D≤(n-(zone F x).card)/r+
      (D-(n-(zone F x).card)/r) by omega)
    rw [Nat.add_mul] at hh
    omega
  have all := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    ground_card,smul_eq_mul,smul_eq_mul,←Finset.sum_mul] at all
  have area := zone_area law
  let s := ∑ x∈Ground n, if 0<r then D-(n-(zone F x).card)/r else 0
  have both : n*(D*r)+4*(StepAP F 1).card≤n*n+4*n+s*r := by dsimp only [s]; omega
  have cut := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (4*w) r)
  unfold price base
  rw [ite_eq_right (by omega : r≠0)]
  apply Nat.sub_le_iff_le_add.mp
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.sub_mul]
  apply Nat.sub_le_iff_le_add.mpr
  change (w*(n*D)+4*w/r*(StepAP F 1).card)*r≤w*(n*n+4*n)+w*s*r
  nlinarith only [Nat.mul_le_mul_left w both,cut]

theorem cost {n a k top r z : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w : ℕ) (b : 100*(z+(∑ x∈Ground n,discount n a k (zone F x).card))+
      r*(∑ x∈Ground n,denied n a k (zone F x).card)≤
      100*(n*((n-1)/a+second n a k))+total n a k top r ((n-1)/a)+r*(n*((n-1)/a))) :
    100*(w*z)+credit a k r w*(StepAP F 1).card≤spent n a k top r w := by
  have h := linear law ((n-1)/a) ((100+r)*w) (firstDen a k)
  have j := linear law (second n a k) (100*w) (nextDen a k)
  have first (t : ℕ) : denied n a k t =
      (if 0<firstDen a k then (n-1)/a-(n-t)/firstDen a k else 0) := by
    unfold denied firstDen
    split_ifs <;> omega
  have eq (t : ℕ) : discount n a k t = denied n a k t+
      (if 0<nextDen a k then second n a k-(n-t)/nextDen a k else 0) := by
    unfold discount denied nextDen
    split_ifs <;> omega
  simp_rw [eq,first] at b
  rw [Finset.sum_add_distrib] at b
  unfold credit spent
  linarith only [h,j,Nat.mul_le_mul_left w b]

#print axioms cost
end JSP233.VisibleWindow
