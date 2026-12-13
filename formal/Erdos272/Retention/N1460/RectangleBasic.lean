module

public import Erdos272.Retention.N1460.RectangleRoot

@[expose] public section
namespace JSP233.RectangleBasic
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem actual_four_width {N L R : ℕ} {F : Finset (Finset ℤ)}
    (hN : 4≤N) (hLR : L≤R) (hRN : R≤N)
    (hF : Legal (Ground N) F) (hAP : ∀ S∈F,IsAP S)
    (hfour : ∀ S∈F,4≤S.card) (hlarge : ∀ S∈F,2≤Step S)
    (hends : ∀ S∈F,Low S≤(L : ℤ) ∧ (R : ℤ)≤High S) :
    (F.card : ℝ)≤(129/200 : ℝ)*L*((N : ℝ)-R)+
      ((L : ℝ)+((N : ℝ)-R))*(Harmonic N-10493/5000)+(N : ℝ)/3 := by
  let D := (N-1)/3
  let w : ℝ := (L : ℝ)+((N : ℝ)-R)
  have hD : 1≤D := by dsimp only [D];omega
  have hDN : D≤N := by dsimp only [D];omega
  have h := EXTruncated67702.actual_truncated_count (M:=D) (J:=∅) hRN hD le_rfl
    hF hAP hfour hlarge hends (by simp) (by simp) (by
      intro d hd hDd
      have hdD := (Finset.mem_Icc.mp hd).2
      dsimp only [D] at hDd
      omega)
  have hDw : (3 : ℝ)*D≤(N : ℝ)-1 := by
    have hh : 3*D≤N-1 := by dsimp only [D];omega
    have hhR : (3 : ℝ)*D≤((N-1 : ℕ) : ℝ) := by exact_mod_cast hh
    rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at hhR
    exact hhR
  have hRNr : (R : ℝ)≤N := by exact_mod_cast hRN
  have hLRr : (L : ℝ)≤R := by exact_mod_cast hLR
  have hw : 0≤w := by dsimp only [w];positivity
  have hwN : w≤N := by dsimp only [w];linarith only [hLRr]
  have hcap : (D : ℝ)+1≤(1/3 : ℝ)*((N : ℝ)+1)+1/3 := by linarith only [hDw]
  have herr : w*(1/3 : ℝ)/((1/3)*((N : ℝ)+1))≤1 := by
    apply (div_le_iff₀ (show (0 : ℝ)<(1/3)*((N : ℝ)+1) by positivity)).mpr
    linarith only [hwN]
  have ht := EXHarmonic67702.weighted_harmonic_tail hDN (by norm_num : (0 : ℝ)<1/3)
    hw hcap herr
  norm_num only [one_div_div] at ht
  have hl := mul_le_mul_of_nonneg_left EXLog67702.log_three_lower hw
  norm_num only [Finset.card_empty,Nat.cast_zero,sub_zero] at h
  change (F.card : ℝ)≤(129/200 : ℝ)*L*((N : ℝ)-R)+w*(Harmonic D-1)+(D : ℝ)-1 at h
  dsimp only [w] at h ht hl ⊢
  nlinarith only [h,ht,hl,hDw]

/-- First projection, before restricting the steps of avoiders. -/
theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 1460≤N) (hi : N<1500) (g : Start N c L R F P T)
    (k : ℝ) (price : DyadicWidth20258.coefficient L≤k) :
    (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
      (54/5)*N+(k+1/2)*L+(26/5)*Width N L R+882-(137/10)*c+(Omitted N c F).card := by
  let G := GenericRecovery291012.Readded N 12 F (c:ℤ)
  have sub : G⊆F := Finset.sdiff_subset
  have hG := ProfileCount67702.readded_legal g
  have hs := GenericRecovery291012.actual_retained_subset_readded N 12 F (c:ℤ)
  have sm := ReaddedShort67702.actual_small_twoend g.root_mem g.root_left g.left_right
    g.right_ground hG (hs g.right_member) g.right_avoids g.right_lower
    (hs g.left_member) g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := RectangleRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  have ex := actual_four_width (by omega) g.left_right
    g.right_ground legal (fun S hS => (hm S hS).2.1) (fun S hS => (hm S hS).2.2.1)
    (fun S hS => (hm S hS).2.2.2.1) (fun S hS => (hm S hS).2.2.2.2)
  have hex : ((EX (PreparedAP G c L) R).card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (2/3)*N-(10493/5000)*Width N L R := by
    dsimp only [Width]
    linarith only [ex]
  have raw := WeightBasic.raw (fee:=0) (alpha:=2/3) (beta:=10493/5000) g (by omega : 19≤N) (by omega) smallR (by simpa only [add_zero] using hex)
  have rn : (R:ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hN : Harmonic N≤823/100 :=
    (HarmonicSharp39.actual_harmonic_tight N 11 (by omega)).trans (by norm_num)
  have uterm := mul_le_mul_of_nonneg_left hN
    (add_nonneg (Nat.cast_nonneg (α:=ℝ) L) (sub_nonneg.mpr rn))
  have hc := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) L)
  unfold DyadicWidth20258.coefficient at hc
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width] at raw ⊢
  linarith only [raw,hc,uterm,rn,Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) N]

#print axioms profile
end
end JSP233.RectangleBasic
