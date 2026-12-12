module

public import Erdos272.Arithmetic.N2300.ClippedError
public import Erdos272.Resources.LocalizedResource208
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! Actual resource sums, with each physical e_d independently chosen.
No geometry or family-cardinality hypothesis is introduced here. -/
namespace JSP233.ClippedMiddle
open CoprimeDensity52 MiddleJoint51 ResourceSymmetry56 LocalizedMiddle208
open GcdResource208 FrontierGrid208 FrontierDensity208 CovarianceFinite213
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

theorem actual_central_resource {N c L R : ℕ}
    (hc : 1≤c) (hcL : c≤L) (hLR : L≤R) (hRN : R≤N) (hN : N≤1670000)
    (hphase : (L : ℝ)-c≤CovarianceScalar213.Alpha*c)
    (e : ℕ→ℕ) (he : ∀d∈Finset.Icc 1 N,(L-c)/d≤e d ∧e d≤(R-c)/d)
    (hF : ∀t≤N,Rho*t-17/200≤TotientRows208.TotientMass t)
    (hFu : ∀t≤N,TotientRows208.TotientMass t≤(76/125 : ℝ)*t+579/1000)
    (hU : ∀t≤N,Rho*(t : ℝ)^2/2-(61/200)*t≤TotientTriangle t) :
    ((∑d∈Finset.Icc 1 N,ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ)+
      (3/25)*L*((L:ℝ)-c)+c*(HarmonicAbel29.Harmonic c/2-1)≤
      (R : ℝ)^2/2-CovarianceScalar213.K*L^2+
        (L : ℝ)*CovarianceScalar213.Polynomial (Real.log L) := by
  let base := fun d : ℕ=>((coprimeRectangle (c/d) ((R-c)/d)).card : ℝ)+
    (UpperTriangle 0 ((R-c)/d)).card
  let term := fun d : ℕ=>-((c/d : ℕ) : ℝ)*(((L-c)/d : ℕ) : ℝ)+
    ((1-Rho)*(c : ℝ)/d+Zeta c d)^2/(2*Rho)+TotientRows208.RowError (c/d)
  have hcN : c≤N := hcL.trans (hLR.trans hRN)
  have hterm : ∀d∈Finset.Icc 1 N,
      (ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℝ)≤
        base d+(if d≤c then term d else 0) := by
    intro d hd
    by_cases hdc : d≤c
    · rw [if_pos hdc]
      have hr:=resource_frontier_identity (C:=c/d) (he d hd).1 (he d hd).2
      have hrow:=TotientRows208.rectangle_row_lower (c/d) (e d)
      have ht:=hU (e d) ((he d hd).2.trans
        ((Nat.div_le_self _ _).trans ((Nat.sub_le R c).trans hRN)))
      have hh:=TotientCovariance212.row_unconstrained
        (C:=((c/d : ℕ) : ℝ)) (A:=(((L-c)/d : ℕ) : ℝ))
        CovarianceScalar213.rho_pos hrow ht
      rw [centred_row_identity c d] at hh
      rw [←actual_triangle_totient ((R-c)/d)] at hr
      dsimp only [base,term]
      linarith only [hr,hh]
    · rw [if_neg hdc,add_zero]
      have hc0 : c/d=0 := Nat.div_eq_of_lt (by omega)
      have hh:=LocalizedResource208.resource_zero_left (he d hd).1 (he d hd).2
      have hz : coprimeRectangle 0 ((R-c)/d)=∅ := by
        ext p
        simp only [Finset.notMem_empty,iff_false,mem_rectangle]
        omega
      rw [hc0]
      dsimp only [base]
      rw [hc0,hz]
      simpa only [Finset.card_empty,Nat.cast_zero,zero_add] using hh
  have hs:=Finset.sum_le_sum hterm
  have hcut : (∑d∈Finset.Icc 1 N,if d≤c then term d else 0)=
      ∑d∈Finset.Icc 1 c,term d := by
    rw [←Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter,Finset.mem_Icc]
    omega
  have hb : (∑d∈Finset.Icc 1 N,base d)=
      (R : ℝ)^2/2-(c : ℝ)^2/2-((R : ℝ)-c)/2 := by
    simpa only [base,Nat.cast_sum,Nat.cast_add] using physical_base_identity (hcL.trans hLR) hRN
  rw [Finset.sum_add_distrib,hcut,hb] at hs
  have hexpand : (∑d∈Finset.Icc 1 c,term d)=
      -(∑d∈Finset.Icc 1 c,(c/d : ℕ)*(((L-c)/d : ℕ) : ℝ))+
      (1-Rho)^2*c^2/(2*Rho)*reciprocalSquareSum c+
      CovarianceScalar213.Alpha*c*(∑d∈Finset.Icc 1 c,Zeta c d/(d : ℝ))+
      (∑d∈Finset.Icc 1 c,(Zeta c d)^2/(2*Rho))+
      ∑d∈Finset.Icc 1 c,TotientRows208.RowError (c/d) := by
    have ht : ∀d∈Finset.Icc 1 c,term d=
        -(c/d : ℕ)*(((L-c)/d : ℕ) : ℝ)+
        (1-Rho)^2*c^2/(2*Rho)*((d : ℝ)^2)⁻¹+
        CovarianceScalar213.Alpha*c*(Zeta c d/(d : ℝ))+
        (Zeta c d)^2/(2*Rho)+TotientRows208.RowError (c/d) := by
      intro d hd
      have hdR : (0 : ℝ)<d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      dsimp only [term,CovarianceScalar213.Alpha,Rho]
      field_simp [hdR.ne']
      ring
    rw [Finset.sum_congr rfl ht]
    simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,
      reciprocalSquareSum,neg_mul]
  rw [hexpand] at hs
  have hCA : (c : ℝ)*((L : ℝ)-c)≤
      ∑d∈Finset.Icc 1 c,(c/d : ℕ)*(((L-c)/d : ℕ) : ℝ) := by
    have hh:=Finset.single_le_sum (s:=Finset.Icc 1 c)
      (f:=fun d : ℕ=>(c/d : ℕ)*(((L-c)/d : ℕ) : ℝ))
      (fun d hd=>by positivity) (Finset.mem_Icc.mpr ⟨by omega,hc⟩ : 1∈Finset.Icc 1 c)
    simpa only [Nat.div_one,Nat.cast_sub hcL] using hh
  have hZ : Rho*reciprocalSquareSum c≤1 := by
    have hh:=mul_le_mul_of_nonneg_left (actual_square_upper (hcN.trans hN))
      CovarianceScalar213.rho_pos.le
    have he : Rho*(1/Rho)=(1 : ℝ) := by norm_num [Rho]
    rwa [he] at hh
  have hcen:=CovarianceScalar213.central_total (a:=0)
    (Nat.cast_nonneg (α:=ℝ) c)
    le_rfl
    (Real.log_nonneg (show (1 : ℝ)≤c by exact_mod_cast hc)) (mul_nonneg CovarianceScalar213.alpha_bounds.1 (Nat.cast_nonneg _)) hZ
    (weighted_zeta (hcN.trans hN)) (HarmonicAbel29.harmonic_le_one_add_log c)
    (square_zeta hc hcN (hcN.trans hN) hF hFu) (ClippedError.row_error_sum hc)
  have hpoly:=CovarianceScalar213.centre_polynomial_le
    (Real.log_nonneg (show (1 : ℝ)≤c by exact_mod_cast hc))
  have hpolyM:=mul_le_mul_of_nonneg_left hpoly (Nat.cast_nonneg (α:=ℝ) c)
  have hscale:=CovarianceScalar213.scaled_polynomial_mono
    (show (1 : ℝ)≤c by exact_mod_cast hc) (show (c : ℝ)≤L by exact_mod_cast hcL)
  have hRc : (0 : ℝ)≤(R : ℝ)-c := sub_nonneg.mpr (by exact_mod_cast (hcL.trans hLR))
  push_cast
  have hca : (c : ℝ)+((L : ℝ)-c)=(L : ℝ) := by ring
  have price := ClippedError.central (Nat.cast_nonneg (α:=ℝ) c)
    (sub_nonneg.mpr (show (c:ℝ)≤L by exact_mod_cast hcL)) hphase
  rw [hca] at price
  linarith only [hs,hCA,hcen,hpolyM,hscale,hRc,price]

theorem resource {N c L R : ℕ}
    (hL : 1≤L) (hcL : c≤L) (hLR : L≤R) (hRN : R≤N) (hN : N≤720896)
    (e : ℕ→ℕ) (he : ∀d∈Finset.Icc 1 N,(L-c)/d≤e d ∧e d≤(R-c)/d) :
    ((R:ℝ)+(129/200)*L)*(N-R)+
      ((∑d∈Finset.Icc 1 N,ResourceCount (c/d) ((L-c)/d) ((R-c)/d) (e d) : ℕ) : ℝ)+
      (3/25)*L*((L:ℝ)-c)+c*(HarmonicAbel29.Harmonic c/2-1)≤
      (N:ℝ)^2/2-RawEndpoint115.ProfileDeficit L (N-R)+
        L*CovarianceScalar213.Polynomial (Real.log L)+850 := by
  obtain ⟨hF,hFu,hU⟩ := CovarianceWindow213.finite_frontiers hN
  have cap : N≤1670000 := by omega
  unfold RawEndpoint115.ProfileDeficit
  by_cases phase : (L:ℝ)-c≤CovarianceScalar213.Alpha*c
  · have hc : 1≤c := by
      by_contra! hn
      rw [show c=0 by omega,Nat.cast_zero,mul_zero,sub_zero] at phase
      exact (show (0:ℝ)<L by exact_mod_cast hL).not_ge phase
    have main := actual_central_resource hc hcL hLR hRN cap phase e he hF hFu hU
    unfold CovarianceScalar213.K at main
    nlinarith only [main]
  · have old := CovarianceResource213.actual_old_strong_main hL hcL hLR hRN cap e he hF hU
    have eq := CovarianceResource213.low_main_identity (le_of_not_ge phase)
    have gain := ClippedError.low hL hcL
    unfold CovarianceScalar213.K at gain
    nlinarith only [old,eq,gain]

#print axioms resource
end
end JSP233.ClippedMiddle
