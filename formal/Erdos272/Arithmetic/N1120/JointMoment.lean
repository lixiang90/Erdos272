module

public import Erdos272.Resources.GcdResource208
public import Erdos272.Arithmetic.CovarianceScalar213

@[expose] public section
namespace JSP233.JointMoment
open GcdResource208 MiddleJoint51
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

private def weight (q : ℕ) := 4316*(q*q)+2700*q
private def jump (i : ℕ) := 8632*i-1616

private def calcSum (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let q := c/(k+1)
    calcSum c k + (weight q + jump (k+1)*(q-28))

private theorem diffs (q : ℕ) : weight q = ∑ i∈Finset.Icc 1 q,jump i := by
  induction q with
  | zero => simp [weight]
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤q+1),←ih]
    unfold weight jump
    rw [show (q+1)*(q+1)=q*q+2*q+1 by ring]
    omega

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

def fee (c : ℕ) := if c≤398 then 52800 else if c≤626 then 84000 else 104000

private def ok (c : ℕ) := decide (8*calcSum c 28 ≤ 56641*(c*c)+fee c*c)

private theorem numeric {c : ℕ} (hc : c≤790) : 8*calcSum c 28 ≤ 56641*(c*c)+fee c*c := by
  have h : (List.range 791).all ok=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h c (List.mem_range.mpr (by omega)))

noncomputable def credit (c : ℕ) : ℝ := (104000-(fee c:ℝ))/80000

theorem nonneg (c : ℕ) : 0 ≤ credit c := by unfold credit fee; split_ifs <;> norm_num
theorem early {c : ℕ} (h : c≤626) : 25/100 ≤ credit c := by
  unfold credit fee
  rw [ite_eq_left h]
  split <;> norm_num
theorem late {c : ℕ} (h : c≤398) : 64/100 ≤ credit c := by
  unfold credit fee
  rw [ite_eq_left h]
  norm_num

/-- The triangular counts at all physical spacings add up exactly to
the number of pairs. This keeps the floor errors in the quadratic term. -/
theorem moment {c N : ℕ} (hc : c≤790) (cn : c≤N) :
    (∑ d∈Finset.Icc 1 N, ((4316/10000)*((c/d:ℕ):ℝ)^2+(27/100)*((c/d:ℕ):ℝ)-
      (UpperTriangle 0 (c/d)).card)) ≤
      (1/2-CovarianceScalar213.K)*(c:ℝ)^2+(9/5-credit c)*c := by
  have sum : 8*(∑ d∈Finset.Icc 1 N, weight (c/d))≤56641*(c*c)+fee c*c :=
    (Nat.mul_le_mul_left 8 (short hc)).trans (numeric hc)
  have fee : 8*((∑ d∈Finset.Icc 1 N, weight (c/d) : ℕ):ℝ) ≤
      56641*((c:ℝ)*c)+fee c*c := by exact_mod_cast sum
  have tri : 2*((∑ d∈Finset.Icc 1 N,(UpperTriangle 0 (c/d)).card : ℕ):ℝ)+c=(c:ℝ)^2 := by
    exact_mod_cast primitive_triangle_sum_to cn
  simp only [weight,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,←Finset.mul_sum, pow_two] at fee tri ⊢
  unfold CovarianceScalar213.K credit
  linarith only [fee,tri]

#print axioms moment
end JSP233.JointMoment
