module

public import Erdos272.Retention.N8000.DoublePrepare

@[expose] public section
namespace JSP233.DoubleProfile
open StarCompletion APGeometry APCount41 APPrepare49 PreparedClasses50
open HarmonicAbel29 LocalRecovery208 CovarianceFamily214 RootModel291012
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem local_price {L : ℕ} (pos : 1≤L) (small : L<2^11) :
    DyadicWidth20258.coefficient L-Harmonic L ≤ 3313/100 := by
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^11 by exact_mod_cast small.le)
  rw [Real.log_pow] at log
  have two : Real.log 2≤7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  have up : Real.log L≤77/10 := by norm_num at log; linarith only [log,two]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  have harm : Harmonic L≤823/100 :=
    (HarmonicSharp39.actual_harmonic_tight L 11 small).trans (by norm_num)
  unfold DyadicWidth20258.coefficient
  linarith only [up,sq,harm]

theorem final_price {L : ℕ} (pos : 1≤L) (small : L≤1330) :
    Harmonic L≤196/25 ∧ DyadicWidth20258.coefficient L-Harmonic L+196/25≤55/2+281/25 := by
  have pre : Harmonic 1023≤753/100 :=
    (HarmonicSharp39.actual_harmonic_tight 1023 10 (by decide)).trans (by norm_num)
  have harm : Harmonic L≤196/25 := by
    rcases le_total L 1023 with le|le
    · exact ((harmonic_mono le).trans pre).trans (by norm_num)
    have h := extension _ _ le
    have u : (L:ℝ)≤1330 := by exact_mod_cast small
    norm_num at h
    linarith only [h,u,pre]
  have one : (1:ℝ)≤L := by exact_mod_cast pos
  have log := Real.log_le_log (show (0:ℝ)<L by linarith only [one])
    (show (L:ℝ)≤2^10*(131/100) from (show (L:ℝ)≤1330 by exact_mod_cast small).trans (by norm_num))
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at log
  have two : Real.log 2≤347/500 := Real.log_two_lt_d9.le.trans (by norm_num)
  have tail := Real.log_le_sub_one_of_pos (show (0:ℝ)<131/100 by norm_num)
  have up : Real.log L≤29/4 := by norm_num at log; linarith only [log,two,tail]
  have sq := pow_le_pow_left₀ (Real.log_nonneg one) up 2
  refine ⟨harm,?_⟩
  unfold DyadicWidth20258.coefficient
  linarith only [up,sq,harm]

/-- A large right fringe pays for the gap in the count at the left endpoint. -/
theorem profile {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 8000≤N) (hi : N<8500) (lr : L<R) (g : Start N c L R F P T) (unit : ∀ S∈F, IsAP S → (c:ℤ)∉S → Step S=1)
    {x h : ℝ} (high : Harmonic c≤h) (low : 31/4≤h)
    (price : DyadicWidth20258.coefficient L-Harmonic L+h ≤ x+281/25)
    (edge : (2:ℝ)*L/5+11≤(N:ℝ)-R) :
    (114959/80000)*(L:ℝ)^2-(329/200)*L*Width N L R+(Width N L R)^2/2 ≤
      (21/2)*N+x*L-Width N L R+882+(Omitted N c F).card := by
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
      have := DoubleRoot.actual_omitter_size lo (by omega) g.legal g.near_card g.root (sub mem) miss
      omega)
  have smallR : ((SmallAP G).card:ℝ)≤2*(N:ℝ)+ (-(N:ℝ)/2-(L:ℝ)/2-Width N L R+c+1) := by
    dsimp only [Width]
    linarith only [sm]
  have hm := fun S hS => actual_EX_endpoints hG g.root_left (hs g.right_member) g.right_lower
    (ProfileCount67702.readded_outside g) (S:=S) hS
  have legal : Legal (Ground N) (EX (PreparedAP G c L) R) :=
    ⟨fun S hS => hG.1 S (hm S hS).1,fun S hS T hT => hG.2 S (hm S hS).1 T (hm T hT).1⟩
  have ex := FibreExterior.total g.root_mem g.right_ground legal (fun S hS => (hm S hS).2.1) (by
    intro S hS
    obtain ⟨m,ap,_,big,_,_⟩ := hm S hS
    by_contra miss
    have one := unit S (sub m) ap miss
    omega) (fun S hS => (hm S hS).2.2.2.1) (fun S hS =>
      ⟨(actual_prepared_AP_member (Finset.mem_filter.mp hS).1).2.2.2.1,(hm S hS).2.2.2.2.2⟩)
  let adj := (129/200:ℝ)*((c:ℝ)-L)*((N:ℝ)-R)+(c:ℝ)*(Harmonic c-1)
  have hex : ((EX (PreparedAP G c L) R).card:ℝ) ≤
      (129/200:ℝ)*L*((N:ℝ)-R)+Width N L R*Harmonic N+N-
      (1:ℝ)*N-Harmonic N*Width N L R+adj := by
    dsimp only [Width,adj]
    linarith only [ex]
  have raw := DoubleProfile.raw g (by omega : 19≤N) hi lr smallR hex
  have rn : (R:ℝ) ≤ N := by exact_mod_cast g.right_ground
  have hu : (c:ℝ) ≤ L := by exact_mod_cast g.root_left.le
  have uterm := mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) c)
  have hc := mul_le_mul_of_nonneg_right price (Nat.cast_nonneg (α:=ℝ) L)
  unfold DyadicWidth20258.coefficient at hc
  dsimp only [Recovery208.WidthProfile,MiddleCost,CovarianceScalar213.Polynomial,
    GeometryCost,Width,adj] at raw ⊢
  have save := mul_nonneg (sub_nonneg.mpr hu)
    (show 0≤(129/200)*((N:ℝ)-R)-(L:ℝ)/4+h-59/4 by
      linarith only [edge,low,Nat.cast_nonneg (α:=ℝ) L])
  linarith only [raw,hc,uterm,hu,rn,save,Nat.cast_nonneg (α:=ℝ) c,
    Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) N]

#print axioms profile
end
end JSP233.DoubleProfile
