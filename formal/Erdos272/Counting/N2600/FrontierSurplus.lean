module

public import Erdos272.Resources.CovarianceWindow213
public import Erdos272.Counting.N4500.PrimitiveHeight

@[expose] public section
namespace JSP233.FrontierSurplus
open StaircaseGeometry StaircaseCertificate StaircaseSupply StaircaseTailBridge29
open HarmonicAbel29 TotientRows208 FrontierDensity208 LocalizedMiddle208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Remove the diagonal only in row one. In every later row the
diagonal is already missing from the coprime count. -/
private theorem mixed (e : ℕ → ℕ) {w : ℕ} (hw : 1≤w) :
    (∑ i∈Finset.Icc 1 w, (e i:ℝ)*((Nat.totient i:ℝ)/i))-RowError w-1 ≤
      ∑ i∈Finset.Icc 1 w, (MixedSupply (e i) i:ℝ) := by
  have later (i : ℕ) (hi : i∈Finset.Icc 2 w) :
      (e i:ℝ)*((Nat.totient i:ℝ)/i)-((i.divisors.card:ℝ)/2-1) ≤ MixedSupply (e i) i := by
    have two := (Finset.mem_Icc.mp hi).1
    have sub : (Row i (e i)).card ≤ MixedSupply (e i) i := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨m,h⟩ := Finset.mem_filter.mp hj
      have := Finset.mem_Icc.mp m
      have cop := h.symm.gcd_eq_one
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,cop,?_⟩
      rintro rfl
      rw [Nat.gcd_self] at cop
      omega
    rw [←mul_div_assoc]
    have r : ((Row i (e i)).card:ℝ)≤MixedSupply (e i) i := by exact_mod_cast sub
    linarith only [actual_row_lower two (e i),r]
  have first : (e 1:ℝ)≤(MixedSupply (e 1) 1:ℝ)+1 := by
    have a := MixedFloor29.coprimeCount_le_mixedSupply_add_one (e 1) 1
    simp [MixedFloor29.CoprimeCount] at a
    exact_mod_cast a
  have start : Finset.Icc 1 w=insert 1 (Finset.Icc 2 w) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  have a := Finset.sum_le_sum later
  rw [Finset.sum_sub_distrib] at a
  rw [start, Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
  simp only [Nat.totient_one,Nat.cast_one,div_one,mul_one,RowError]
  linarith only [a,first]

private theorem abel (C : Finset (ℕ×ℕ)) (lo : 1≤Width C) (hi : Width C≤720896) :
    let e := fun i => Profile C i-1
    6078/10000*(∑ i∈Finset.Icc 1 (Width C), (e i:ℝ))-(Height C:ℝ)*(17/200) ≤
      ∑ i∈Finset.Icc 1 (Width C), (e i:ℝ)*((Nat.totient i:ℝ)/i) := by
  let b := fun i : ℕ => (Nat.totient i:ℝ)/i
  let h := fun i => ((Profile C i-1:ℕ):ℝ)
  have pref (r) (hr : r∈Finset.Icc 1 (Width C)) :
      -(17/200)≤PrefixSum (fun i => b i-6078/10000) r := by
    rw [prefix_sub_constant]
    have x := (CovarianceWindow213.finite_frontiers hi).1 r (Finset.mem_Icc.mp hr).2
    change Rho*r-17/200≤PrefixSum b r at x
    unfold Rho at x
    linarith only [x,Nat.cast_nonneg (α:=ℝ) r]
  have a := weighted_lower_of_prefix_constant _ h _ _ (Height C) lo (by norm_num : (0:ℝ)≤17/200)
    (Nat.cast_nonneg _) (by dsimp only [h]; exact_mod_cast actual_height_le C 1)
    (fun r _ _ => by dsimp only [h]; exact_mod_cast actual_height_antitone C (Nat.le_succ r)) pref
  simp_rw [mul_sub] at a
  rw [Finset.sum_sub_distrib,←Finset.sum_mul] at a
  change 6078/10000*(∑ i∈Finset.Icc 1 (Width C), h i)-_ ≤ ∑ i∈Finset.Icc 1 (Width C), h i*b i
  linarith only [a]

private theorem side {t : ℕ} (h : 2≤t) (hi : t≤720896) :
    3039/10000*(t:ℝ)^2-(61/200)*t+1 ≤ ∑ i∈Finset.Icc 1 t, (Nat.totient i:ℝ) := by
  have start : Finset.Icc 1 t=insert 1 (Finset.Icc 2 t) := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  have a := (CovarianceWindow213.finite_frontiers hi).2.2 t le_rfl
  unfold Rho TotientTriangle at a
  rw [start,Finset.sum_insert (by simp),Nat.totient_one,Nat.cast_one,←Nat.cast_sum]
  linarith only [a,sq_nonneg (t:ℝ)]

private theorem error {t : ℕ} (h : 2≤t) :
    RowError t ≤ (97/40)*t+(t:ℝ)^2/1000+1/2 := by
  have base := HarmonicSharp39.actual_harmonic_tight 511 9 (by decide)
  have a := RootHeight20258.harmonic_tangent t 512 (by decide)
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at a base
  have b : Harmonic t≤117/20+(t:ℝ)/512 := by linarith only [a,base]
  nlinarith only [row_error_identity (show 1≤t by omega),SimplexMoment57.actual_divisor_first_moment t,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) t),sq_nonneg (t:ℝ)]

/-- Use the finite totient bounds on both axes and on the entire
antitone profile. Only the mixed rows pay a divisor error. -/
theorem actual {C : Finset (ℕ×ℕ)} (valid : ∀p∈C,Valid p)
    (hl : 2≤Height C) (hr : 2≤Width C) (l : Height C≤720896) (r : Width C≤720896) :
    let h : ℝ := Height C
    let w : ℝ := Width C
    ((Family C).card:ℝ)+(3039/10000)*h^2+(3029/10000)*w^2-(1961/5000)*h*w-
      (139/100)*h-(373/100)*w-4 ≤ (PrimitivePool (Family C)).card := by
  have d : ((Family C).card:ℝ)≤(Family (ValidDown C)).card := by
    exact_mod_cast validDown_demand_mono valid
  have m := mixed (fun i => Profile C i-1) (show 1≤Width C by omega)
  have a := abel C (by omega) r
  dsimp only at a ⊢
  linarith only [d.trans (actual_demand_le C),actual_pool_eq_totient C hl hr,m,a,
    actual_height_sum_le_rectangle C,side hl l,side hr r,error hr]

#print axioms actual
end
end JSP233.FrontierSurplus
