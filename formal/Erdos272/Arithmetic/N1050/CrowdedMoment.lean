module

public import Erdos272.Arithmetic.N1095.CrossMoment
public import Erdos272.Arithmetic.CovarianceScalar213

@[expose] public section
namespace JSP233.CrowdedMoment
open GcdResource208 MiddleJoint51
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-- The short rows fit in 12 bits each. The sieve in CrowdedTriangle
checks their validity independently of the choice of these bounds. -/
def weight (q : ℕ) := if q≤96 then
    (0xf81f3aee3e97e46dfbda1d5dd05cbcc6fc28bdab9bb49b06ac0a84a369fd9b19749378fb8b387f8398057ca7947527216e56b267c64b60f5e45aa57b54951b4e84be48a45e43140b3db3b838a36534031c2f22d12a928c26b24d22920e1ee1d21b519c17e16a14e13812110c0f50e20cc0bb0a909b08907c06c05f05204803c03402a02201a01400e00a006003001000000 / 4096^q) % 4096
  else CrossMoment.weight q

private theorem adjacent (q : ℕ) : weight q≤weight (q+1) := by
  by_cases small : q≤96
  · have ok : (List.range 97).all (fun i => decide (weight i≤weight (i+1)))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp ok q (List.mem_range.mpr (by omega)))
  rw [weight,weight,ite_eq_right small,ite_eq_right (by omega : ¬q+1≤96)]
  unfold CrossMoment.weight
  apply min_le_min <;> apply Nat.div_le_div_right <;> gcongr <;> omega

theorem baseline {q : ℕ} (small : q≤96) : 39213*(q*q)<100000*(weight q+1) := by
  have ok : (List.range 97).all (fun i => decide (39213*(i*i)<100000*(weight i+1)))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok q (List.mem_range.mpr (by omega)))

private def jump (i : ℕ) := weight i-weight (i-1)

private def calcSum (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let q := c/(k+1)
    calcSum c k + (weight q + jump (k+1)*(q-28))

private theorem diffs (q : ℕ) : weight q = ∑ i∈Finset.Icc 1 q,jump i := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤q+1),←ih]
    have mono := adjacent q
    rw [jump,Nat.add_sub_cancel,Nat.add_sub_of_le mono]

private theorem value (c k : ℕ) : calcSum c k =
    ∑ i∈Finset.Icc 1 k, (weight (c/i)+jump i*(c/i-28)) := by
  induction k with
  | zero => simp [calcSum]
  | succ k ih => rw [calcSum,Finset.sum_Icc_succ_top (by omega : 1≤k+1),ih]

/-- Split the quotient sum at 28. If d exceeds 28, every nonzero
increment has index at most 28. The tail can therefore be transposed. -/
private theorem short {c N : ℕ} (cap : c≤790) :
    (∑ d∈Finset.Icc 1 N, weight (c/d)) ≤ calcSum c 28 := by
  let D := (Finset.Icc 1 N).filter (fun d => ¬ d≤28)
  have eq (d) (hd : d∈D) :
      weight (c/d)=∑ i∈Finset.Icc 1 28, if i≤c/d then jump i else 0 := by
    have big := (Finset.mem_filter.mp hd).2
    have small : c/d<29 := (Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr (by omega)
    rw [diffs,←Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_Icc]
    omega
  have part : (Finset.Icc 1 N).filter (fun d => d≤28) ⊆ Finset.Icc 1 28 := by
    intro d hd
    obtain ⟨h,t⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1,t⟩
  rw [←Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun d => d≤28),
    value,Finset.sum_add_distrib]
  apply Nat.add_le_add (Finset.sum_le_sum_of_subset_of_nonneg part (fun _ _ _ => Nat.zero_le _))
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  have sub : D.filter (fun d => i≤c/d) ⊆ Finset.Ioc 28 (c/i) := by
    intro d hd
    obtain ⟨h,le⟩ := Finset.mem_filter.mp hd
    obtain ⟨_,lo⟩ := Finset.mem_filter.mp h
    have p := (Nat.le_div_iff_mul_le (show 0<d by omega)).mp le
    exact Finset.mem_Ioc.mpr ⟨by omega,(Nat.le_div_iff_mul_le (Finset.mem_Icc.mp hi).1).mpr
      (by rwa [Nat.mul_comm])⟩
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm _ (jump i)]
  exact Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans_eq (Nat.card_Ioc ..))

def saving (c : ℕ) := if c≤380 then 265 else if c≤592 then 225 else 195

private def ok (c : ℕ) := decide (80000*calcSum c 28+800*saving c*c ≤ 56641*(c*c)+104000*c+240000)

private theorem numeric {c : ℕ} (hc : c≤790) :
    80000*calcSum c 28+800*saving c*c ≤ 56641*(c*c)+104000*c+240000 := by
  have h : (List.range 791).all ok=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h c (List.mem_range.mpr (by omega)))

noncomputable def credit (c : ℕ) : ℝ := (saving c:ℝ)/100

theorem all (c : ℕ) : 195/100 ≤ credit c := by unfold credit saving; split_ifs <;> norm_num
theorem early {c : ℕ} (h : c≤592) : 225/100 ≤ credit c := by
  unfold credit saving
  rw [ite_eq_left h]
  split <;> norm_num
theorem late {c : ℕ} (h : c≤380) : 265/100 ≤ credit c := by
  unfold credit saving
  rw [ite_eq_left h]
  norm_num

/-- Sum the integral estimates over physical spacings, with an exact
triangular sum for the unshifted coprime pairs. -/
theorem moment {c N : ℕ} (hc : c≤790) (cn : c≤N) :
    (∑ d∈Finset.Icc 1 N, ((weight (c/d):ℝ)-(UpperTriangle 0 (c/d)).card)) ≤
      (1/2-CovarianceScalar213.K)*(c:ℝ)^2+(9/5-credit c)*c+3 := by
  have sum : 80000*(∑ d∈Finset.Icc 1 N,weight (c/d))+800*saving c*c ≤
      56641*(c*c)+104000*c+240000 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 80000 (short hc)) _).trans (numeric hc)
  have fee : 80000*((∑ d∈Finset.Icc 1 N, weight (c/d) : ℕ):ℝ)+800*saving c*c ≤
      56641*((c:ℝ)*c)+104000*c+240000 := by exact_mod_cast sum
  have tri : 2*((∑ d∈Finset.Icc 1 N,(UpperTriangle 0 (c/d)).card : ℕ):ℝ)+c=(c:ℝ)^2 := by
    exact_mod_cast primitive_triangle_sum_to cn
  simp only [Nat.cast_sum,Finset.sum_sub_distrib,pow_two] at fee tri ⊢
  unfold CovarianceScalar213.K credit
  linarith only [fee,tri]

#print axioms moment
end JSP233.CrowdedMoment
