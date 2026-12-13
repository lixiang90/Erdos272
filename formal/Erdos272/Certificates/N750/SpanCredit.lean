module

public import Erdos272.Counting.N750.SpanArea

public import Erdos272.Counting.N950.MarginCharge
public import Erdos272.Counting.N750.SpanMarks
public import Erdos272.Certificates.N2000.SplitCredit
public import Erdos272.Counting.N1050.CrowdedMass

@[expose] public section
namespace JSP233.SpanWindow
open StarCompletion APClasses88404 StrideWindow ConcentratedPopulation20258
open CoverWindow (zone zone_sub zone_segment zone_area outside)
open scoped Classical BigOperators
set_option autoImplicit false

open MarginWindow (nextDen)
open OffsetWindow (total)
open SpanArea (floor_area trim acceptable)

def price (n w t r : ℕ) := (6480000-400*share n t r)*w/(1620000*r)

def base (n w t r : ℕ) := if r=0 then w*(n*((n-1)/t))
  else w*((1620000-99*share n t r)*n*n+(3240000-200*share n t r)*(n+1))/(1620000*r)

def credit (n a k r w : ℕ) :=
  price n ((100+r)*w) a (radius n a k)+price n (100*w) (2*a-min k (a/2)) (nextDen a k)

def spent (n a k top r w : ℕ) :=
  w*total n a k top r ((n-1)/a) + base n ((100+r)*w) a (radius n a k)+
  base n (100*w) (2*a-min k (a/2)) (nextDen a k)

private theorem linear {n : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w t r δ : ℕ) (small : r≤t) (ok : acceptable n (share n t r) δ) :
    w*(n*((n-1)/t))+price n w t r*(StepAP F 1).card ≤ base n w t r +
      w*(∑ x∈Ground n, if 0<r then (n-1)/t-(n-trim δ (zone F x).card)/r else 0) := by
  by_cases pos : 0<r
  swap
  · simp [price,base,show r=0 by omega]
  let D := (n-1)/t
  let y := share n t r
  have hy : y≤4050 := min_le_left ..
  have top : 9000*(D*r)+y*n≤9000*n := by
    have h : y*n≤9000*(n-D*r) :=
      (Nat.mul_le_mul_right n (min_le_right ..)).trans (Nat.div_mul_le_self ..)
    have le : D*t≤n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
    have := (Nat.mul_le_mul_left D small).trans le
    omega
  have point (x) (hx : x∈Ground n) :
      9000*(D*r)+max (9000*trim δ (zone F x).card) (y*n)≤
        9000*n+9000*((if 0<r then D-(n-trim δ (zone F x).card)/r else 0)*r) := by
    rw [ite_eq_left pos]
    have b := (Finset.card_le_card (zone_sub law hx)).trans_eq (ground_card n)
    have tb : trim δ (zone F x).card≤n := by unfold trim; split <;> omega
    have cut := Nat.div_mul_le_self (n-trim δ (zone F x).card) r
    have hh := Nat.mul_le_mul_right r (show D≤(n-trim δ (zone F x).card)/r+
      (D-(n-trim δ (zone F x).card)/r) by omega)
    rw [Nat.add_mul] at hh
    omega
  have all := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    ground_card,smul_eq_mul,smul_eq_mul,←Finset.mul_sum,←Finset.sum_mul] at all
  have area := floor_area law y δ hy ok
  let s := ∑ x∈Ground n, if 0<r then D-(n-trim δ (zone F x).card)/r else 0
  have e : (1620000-99*y)+99*y=1620000 := by omega
  have both : 1620000*r*(n*D)+(6480000-400*y)*(StepAP F 1).card≤
      (1620000-99*y)*n*n+(3240000-200*y)*(n+1)+1620000*r*s := by
    dsimp only [s]
    nlinarith only [area,all,congrArg (· * (n*n)) e]
  have cut := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self ((6480000-400*y)*w) (1620000*r))
  unfold price base
  rw [ite_eq_right (by omega : r≠0)]
  apply Nat.sub_le_iff_le_add.mp
  apply (Nat.le_div_iff_mul_le (by omega : 0<1620000*r)).mpr
  rw [Nat.sub_mul]
  apply Nat.sub_le_iff_le_add.mpr
  change (w*(n*D)+(6480000-400*y)*w/(1620000*r)*(StepAP F 1).card)*(1620000*r)≤
    w*((1620000-99*y)*n*n+(3240000-200*y)*(n+1))+w*s*(1620000*r)
  nlinarith only [Nat.mul_le_mul_left w both,cut]

theorem cost {n a k top r z : ℕ} {F : Finset (Finset ℤ)} (law : Legal (Ground n) F)
    (w : ℕ) (b : 100*(z+(∑ x∈Ground n,discount n a k (zone F x).card))+
      r*(∑ x∈Ground n,denied n a k (zone F x).card)≤
      100*(n*((n-1)/a+second n a k))+total n a k top r ((n-1)/a)+r*(n*((n-1)/a))) :
    100*(w*z)+credit n a k r w*(StepAP F 1).card≤spent n a k top r w := by
  have h := linear law ((100+r)*w) a (radius n a k) (cutoff n a k)
    (by unfold radius; split <;> omega) (by
      unfold radius cutoff
      by_cases t : upgrade n a k
      · simpa only [ite_eq_left t] using (show acceptable n (share n a (a-k-1)) ((k+2)*((n-1)/a)) from t)
      · simp [t,acceptable])
  have j := linear law (100*w) (2*a-min k (a/2)) (nextDen a k) 0
    (by unfold nextDen; omega) (by simp [acceptable])
  simp only [show ∀ u,trim 0 u=u from fun u => by simp [trim]] at j
  have eq (t : ℕ) : discount n a k t = denied n a k t+
      (if 0<nextDen a k then second n a k-(n-t)/nextDen a k else 0) := by
    unfold discount denied nextDen
    split_ifs <;> omega
  simp_rw [eq] at b
  unfold denied at b
  rw [Finset.sum_add_distrib] at b
  unfold credit spent
  unfold second at b
  linarith only [h,j,Nat.mul_le_mul_left w b]

#print axioms cost
end JSP233.SpanWindow
