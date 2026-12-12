module

public import Erdos272.Resources.CovarianceWindow213

@[expose] public section
namespace JSP233.ClippedError
open HarmonicAbel29 TotientRows208 FrontierDensity208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Keep the linear term in the divisor error, including the loss of
one before taking the integer part at each spacing. -/
private theorem row {c d : ℕ} (hd : d∈Finset.Icc 1 c) :
    RowError (c/d)+(c:ℝ)/2*(1/(d:ℝ))-1 ≤
      ((c:ℝ)/(2*d))*Real.log ((c:ℝ)/d) := by
  obtain ⟨pos,le⟩ := Finset.mem_Icc.mp hd
  have one : 1≤c/d := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  have up : (c:ℝ)/d≤((c/d:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<d)).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (c/d))).le
  have cross := mul_le_mul_of_nonneg_left (HarmonicAbel29.harmonic_le_one_add_log (c/d))
    (Nat.cast_nonneg (α:=ℝ) (c/d))
  apply le_trans _ (FrontierSum208.row_error_physical (c:=c) le_rfl hd)
  rw [show (c:ℝ)/2*(1/(d:ℝ))=(c:ℝ)/d/2 by ring]
  nlinarith only [row_error_identity one,SimplexMoment57.actual_divisor_first_moment (c/d),cross,up]

theorem row_error_sum {c : ℕ} (hc : 1≤c) :
    (∑d∈Finset.Icc 1 c,RowError (c/d))+c*(Harmonic c/2-1)≤
      (c : ℝ)*((Real.log c)^2/4+Real.log c/2) := by
  have hs := Finset.sum_le_sum (s:=Finset.Icc 1 c) (fun d hd => row hd)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hs
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,mul_one] at hs
  have he : (∑d∈Finset.Icc 1 c,((c : ℝ)/(2*d))*Real.log ((c : ℝ)/d))=
      ((c : ℝ)/2)*(∑d∈Finset.Icc 1 c,SimplexMoment57.LogKernel c 1 d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (0 : ℝ)<d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hc0 : (0 : ℝ)<c := by exact_mod_cast (show 0<c by omega)
    dsimp only [SimplexMoment57.LogKernel]
    rw [Real.log_div hc0.ne' hd0.ne']
    norm_num only [pow_one]
    ring
  rw [he] at hs
  have hk:=SimplexMoment57.actual_log_kernel_sum hc 1
  norm_num only [pow_one,Nat.reduceAdd,Nat.cast_ofNat] at hk
  have hm:=mul_le_mul_of_nonneg_left hk
    (show (0 : ℝ)≤(c : ℝ)/2 by positivity)
  unfold Harmonic
  nlinarith only [hs,hm]

open CovarianceScalar213

theorem central {c a : ℝ} (hc : 0≤c) (ha : 0≤a) (phase : a≤Alpha*c) :
    -K*c^2-c*a≤-K*(c+a)^2-(3/25)*(c+a)*a := by
  have side := phase.trans (mul_le_mul_of_nonneg_right alpha_bounds.2 hc)
  unfold K
  nlinarith only [mul_le_mul_of_nonneg_right side ha,mul_nonneg hc ha]

theorem low {L c : ℕ} (h : 1≤L) (le : c≤L) :
    -(L:ℝ)^2/2+L*FrontierSum208.Polynomial (Real.log L)+
      (3/25)*L*((L:ℝ)-c)+c*(Harmonic c/2-1)≤
      -K*(L:ℝ)^2+L*Polynomial (Real.log L)+850 := by
  have pos : (0:ℝ)<L := by exact_mod_cast h
  have log := Real.log_le_sub_one_of_pos (show (0:ℝ)<(L:ℝ)/128 by positivity)
  rw [Real.log_div pos.ne' (by norm_num),
    show (128:ℝ)=2^7 by norm_num,Real.log_pow] at log
  norm_num at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have growth : Real.log L≤4+(L:ℝ)/128 := by linarith only [log,two]
  have u : Harmonic c≤1+Real.log L := (harmonic_mono le).trans (HarmonicAbel29.harmonic_le_one_add_log L)
  have left : (c:ℝ)≤L := by exact_mod_cast le
  have cost : (c:ℝ)*(Harmonic c/2-1)≤L*((4+(L:ℝ)/128)/2-1/2) := by
    have x := mul_le_mul_of_nonneg_left (u.trans (add_le_add_right growth 1))
      (Nat.cast_nonneg (α:=ℝ) c)
    nlinarith only [x,left,mul_le_mul_of_nonneg_left left pos.le]
  have gap := congrArg (fun z : ℝ => (L:ℝ)*z) (old_new_gap (Real.log L))
  unfold K
  nlinarith only [cost,gap,sq_nonneg ((L:ℝ)-96),mul_le_mul_of_nonneg_left growth pos.le,
    mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) c),sq_nonneg (L:ℝ),pos]

#print axioms row_error_sum
#print axioms low
end
end JSP233.ClippedError
