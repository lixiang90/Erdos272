module

public import Erdos272.Graded.N400.GradeVacant

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion APClasses88404 GradeMass
open FirstSparseCut20258 PrivatePairExistence Density41
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {m n d q k z B A M : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- The coefficient is the smaller of the price for an absent interval
and the secant slope for the loss of width, clipped to nonnegative values. -/
def slope (m q : ℕ) := min (4*m) (2*q+1-m)

private theorem rectangle (lo : 1≤k) (high : k≤m) (box : 4*(A+M)≤(q+1-k)^2)
    (pay : z≤(k*m+M)*B) :
    4*m*B*A+slope m q*z≤m*B*(q^2+slope m q) := by
  let a := slope m q
  have cap : a≤4*m := min_le_left _ _
  have width : 4*(A+M)+(k-1)*a≤q^2 := by
    by_cases zero : a=0
    · rw [zero,Nat.mul_zero,Nat.add_zero]
      exact box.trans (Nat.pow_le_pow_left (by omega) 2)
    have le : a≤2*q+1-m := min_le_right _ _
    by_cases small : k≤q+1
    · zify [small,lo] at box ⊢
      have p : (k:ℤ)+a≤2*q+1 := by omega
      nlinarith only [box,mul_le_mul_of_nonneg_left p (show 0≤(k:ℤ)-1 by omega)]
    have : 4*(A+M)=0 := by simpa [Nat.sub_eq_zero_of_le (by omega : q+1≤k)] using box
    rw [this,zero_add]
    zify [lo]
    nlinarith only [sq_nonneg ((q:ℤ)-(k-1)),
      mul_le_mul_of_nonneg_left (show (k:ℤ)+a≤2*q+1 by omega) (show 0≤(k:ℤ)-1 by omega)]
  change 4*m*B*A+a*z≤m*B*(q^2+a)
  have shape : 4*(A+M)+k*a≤q^2+a := by
    rw [Nat.sub_mul,one_mul] at width
    omega
  linarith only [Nat.mul_le_mul_left a pay,Nat.mul_le_mul_left (m*B) shape,
    Nat.mul_le_mul_right (B*M) cap]

/-- Linear charge on the same truncated defect for every stride.
No choice of a minimum size or of a defect interval is needed. -/
theorem deficit (hi : n≤720) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (low : 7≤m) (pos : 0<d) :
    let q := (n-1)/d+2
    4*m*(allowance n)*(StepAP F d).card+slope m q*mass F≤m*(allowance n)*(q^2+slope m q) := by
  let q := (n-1)/d+2
  have full : mass F≤(m*m+0)*(allowance n) := by
    have mem := (actual_sparse_membership.mp cut.omitter).1
    have hit := meets_of_mem law mem (Finset.card_pos.mp (by rw [cut.size]; omega))
    have h := charge (M:=∅) hi law cut low (law.1 T mem) (fun S hs miss => (miss (hit S hs)).elim)
    rwa [cut.size,Finset.card_empty] at h
  rcases (StepAP F d).eq_empty_or_nonempty with e|ne
  · exact rectangle (q:=q) (by omega) le_rfl (by rw [e,Finset.card_empty];simp) full
  obtain ⟨K,sub,M,big,space,out⟩ := holes law pos ne
  by_cases small : K.card≤m
  · exact rectangle (q:=q) big small space (charge hi law cut low sub out)
  apply rectangle (q:=q) (by omega) le_rfl _ full
  exact le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.zero_le _) _))
    (space.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left (by omega : m≤K.card) _) 2))

end JSP233.GradeBlank
