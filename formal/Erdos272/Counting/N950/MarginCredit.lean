module

public import Erdos272.Counting.N950.MarginArea
public import Erdos272.Counting.N950.MarginMarks
public import Erdos272.Certificates.N2000.SplitCredit
public import Erdos272.Counting.N1050.CrowdedMass

@[expose] public section
namespace JSP233.MarginWindow
open StarCompletion APClasses88404 StrideWindow ConcentratedPopulation20258
open CoverWindow (zone zone_sub zone_segment zone_area outside)
open scoped Classical BigOperators
set_option autoImplicit false

open SplitWindow (firstDen)
open VisibleWindow (denied total)

def nextDen (a k : ℕ) := 2*a-2*k-2
def share (t r : ℕ) := 100*(t-r)/t
def price (w t r : ℕ) := (800-4*share t r)*w/(200*r)
def base (n w t r : ℕ) := if r=0 then w*(n*((n-1)/t))
  else w*((200-share t r)*n*n+800*n)/(200*r)

def credit (a k r w : ℕ) :=
  price ((100+r)*w) a (firstDen a k)+price (100*w) (2*a-min k (a/2)) (nextDen a k)

def spent (n a k top r w : ℕ) :=
  w*total n a k top r ((n-1)/a) + base n ((100+r)*w) a (firstDen a k)+
  base n (100*w) (2*a-min k (a/2)) (nextDen a k)

private theorem linear {n : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w t r : ℕ) (small : r≤t) :
    w*(n*((n-1)/t))+price w t r*(StepAP F 1).card ≤ base n w t r +
      w*(∑ x∈Ground n, if 0<r then (n-1)/t-(n-(zone F x).card)/r else 0) := by
  by_cases pos : 0<r
  swap
  · simp [price,base,show r=0 by omega]
  let D := (n-1)/t
  let y := share t r
  have bound : y*t≤100*(t-r) := Nat.div_mul_le_self _ _
  rw [Nat.mul_sub] at bound
  have hy : y≤100 := le_of_mul_le_mul_right (by omega : y*t≤100*t) (by omega)
  have top : 100*(D*r)+y*n≤100*n := by
    have h : 100*r≤(100-y)*t := by rw [Nat.sub_mul]; omega
    have e : (100-y)+y=100 := by omega
    have le : D*t≤n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
    nlinarith only [Nat.mul_le_mul_left D h,Nat.mul_le_mul_left (100-y) le,congrArg (· * n) e]
  have point (x) (hx : x∈Ground n) :
      100*(D*r)+max (100*(zone F x).card) (y*n)≤
        100*n+100*((if 0<r then D-(n-(zone F x).card)/r else 0)*r) := by
    rw [ite_eq_left pos]
    have b := (Finset.card_le_card (zone_sub law hx)).trans_eq (ground_card n)
    have cut := Nat.div_mul_le_self (n-(zone F x).card) r
    have hh := Nat.mul_le_mul_right r (show D≤(n-(zone F x).card)/r+
      (D-(n-(zone F x).card)/r) by omega)
    rw [Nat.add_mul] at hh
    omega
  have all := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    ground_card,smul_eq_mul,smul_eq_mul,←Finset.mul_sum,←Finset.sum_mul] at all
  have area := floor_area law y hy
  let s := ∑ x∈Ground n, if 0<r then D-(n-(zone F x).card)/r else 0
  have e : (200-y)+y=200 := by omega
  have both : 200*r*(n*D)+(800-4*y)*(StepAP F 1).card≤
      (200-y)*n*n+800*n+200*r*s := by
    dsimp only [s]
    nlinarith only [area,all,congrArg (· * (n*n)) e]
  have cut := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self ((800-4*y)*w) (200*r))
  unfold price base
  rw [ite_eq_right (by omega : r≠0)]
  apply Nat.sub_le_iff_le_add.mp
  apply (Nat.le_div_iff_mul_le (by omega : 0<200*r)).mpr
  rw [Nat.sub_mul]
  apply Nat.sub_le_iff_le_add.mpr
  change (w*(n*D)+(800-4*y)*w/(200*r)*(StepAP F 1).card)*(200*r)≤
    w*((200-y)*n*n+800*n)+w*s*(200*r)
  nlinarith only [Nat.mul_le_mul_left w both,cut]

theorem cost {n a k top r z : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w : ℕ) (b : 100*(z+(∑ x∈Ground n,discount n a k (zone F x).card))+
      r*(∑ x∈Ground n,denied n a k (zone F x).card)≤
      100*(n*((n-1)/a+second n a k))+total n a k top r ((n-1)/a)+r*(n*((n-1)/a))) :
    100*(w*z)+credit a k r w*(StepAP F 1).card≤spent n a k top r w := by
  have h := linear law ((100+r)*w) a (firstDen a k) (by unfold firstDen; omega)
  have j := linear law (100*w) (2*a-min k (a/2)) (nextDen a k) (by unfold nextDen; omega)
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
  unfold second at b
  linarith only [h,j,Nat.mul_le_mul_left w b]

#print axioms cost
end JSP233.MarginWindow
