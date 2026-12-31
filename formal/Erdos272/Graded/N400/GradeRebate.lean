module

public import Erdos272.Graded.N400.GradePosition
public import Erdos272.Graded.N400.GradeColumn

@[expose] public section
namespace JSP233.GradeColumn
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29
open LowSteps32 APGeometry AffineLine30 StaircaseGeometry StaircaseCertificate
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- For a fixed stride, maximize the convex quadratic on the allowed
range of left heights. Do not discard the distance to the first right hit. -/
def loss (c L t s q : ℝ) := max 0 (q*c^2-(s+t)*c*(L-c))

private theorem endpoints {c L H d k t s q : ℝ} (dd : 0<d) (hp : 0≤H)
    (left : H*d≤c) (right : L-c≤k*d) (qp : 0≤q) (st : 0≤s+t) :
    q*H^2-(s+t)*H*k ≤ loss c L t s q*(1/d^2) := by
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hd := mul_nonneg hp dd.le
  have low := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left left qp) hd
  have high := mul_le_mul_of_nonneg_left right (mul_nonneg st hd)
  rcases le_total (q*c) ((s+t)*(L-c)) with le|le
  · apply le_trans _ (le_max_left _ _)
    linarith only [low,high,mul_le_mul_of_nonneg_right le hd]
  apply le_trans _ (le_max_right _ _)
  linarith only [low,high,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr left)]

variable {N c L : ℕ} {F : Finset (Finset ℤ)} {t s q l v : ℝ}

/-- Spend an arbitrary part of the first compulsory column on the
linear term. This can be useful even when the distance is only one. -/
def Plan (t s q l v : ℝ) : Prop :=
  0≤t ∧ 0≤l ∧ 0≤s+t ∧ ∃ z, 0≤z ∧ Fits t (s+z) q (l+z) v

private theorem single {d : ℕ} (hi : N≤698) (hc : (c:ℤ)∈Ground N)
    (inside : ∀ S∈F,S⊆Ground N) (ap : ∀ S∈F,IsAP S)
    (root : Rooted F c) (long : ∀ S∈F,4≤S.card) (cl : c<L)
    (hit : ∀ S∈F,∃ x∈S,(L:ℤ)≤x) (fit : Plan t s q l v)
    (pos : 0<d) :
    let U := StepClass F (trueStep c) (d:ℤ)
    (1+t)*U.card-((gcdStepPool c d U).card:ℝ)≤
      loss c L t s q*(1/(d:ℝ)^2)+l*c*(1/(d:ℝ))+v := by
  have dz : (0:ℤ)<d := by exact_mod_cast pos
  have dp : (0:ℝ)<d := by exact_mod_cast pos
  obtain ⟨C,eq,valid,bounds⟩ := actual_class_coordinates N c F inside ap root long hc d pos
  have far (p : ℕ×ℕ) (hp : p∈C) : (L:ℤ)≤c+p.2*(d:ℤ) := by
    have member : mapSet c d (Window p.1 p.2)∈StepClass F (trueStep c) (d:ℤ) := by
      rw [←eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)
    obtain ⟨x,hx,ge⟩ := hit _ (Finset.mem_filter.mp member).1
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    unfold affine at ge
    linarith only [ge,mul_le_mul_of_nonneg_left (mem_window _ _ _ |>.mp hz).2 dz.le]
  have a : Height C*d≤leftCapacity c := (Nat.le_div_iff_mul_le pos).mp
    (Finset.sup_le fun p hp => (Nat.le_div_iff_mul_le pos).mpr (bounds p hp).1)
  have b : Width C*d≤rightCapacity N c := (Nat.le_div_iff_mul_le pos).mp
    (Finset.sup_le fun p hp => (Nat.le_div_iff_mul_le pos).mpr (bounds p hp).2)
  unfold leftCapacity at a
  unfold rightCapacity at b
  have := (mem_ground _ _).mp hc
  have left : (Height C:ℝ)*d≤c := by exact_mod_cast (show Height C*d≤c by omega)
  have lh : Height C≤698 := (Nat.le_mul_of_pos_right _ pos).trans (by omega)
  have rh : Width C≤698 := (Nat.le_mul_of_pos_right _ pos).trans (by omega)
  dsimp only
  rw [←eq,mapFamily_card _ _ dz,family_card,gcdStepPool_mapFamily_card _ _ dz]
  obtain ⟨_,lp,st,z,zp,paid0⟩ := fit
  obtain ⟨_,_,_,qp,_,vp,_⟩ := id paid0
  rcases C.eq_empty_or_nonempty with e|ne
  · rw [e,Finset.card_empty,Nat.cast_zero,mul_zero,zero_sub]
    exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (by unfold loss; positivity)
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image C Prod.snd ne
  have r : L≤c+p.2*d := by exact_mod_cast far p hp
  have right : (L:ℝ)-c≤p.2*(d:ℝ) := by
    rw [sub_le_iff_le_add,add_comm]; exact_mod_cast r
  have pk : 0<p.2 := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at r;omega)
  have paid := count ne valid paid0 pk hmin lh rh
  have saving := endpoints dp (Nat.cast_nonneg _) left right qp st
  have lin : l*(Height C:ℝ)≤l*c*(1/(d:ℝ)) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ dp,mul_assoc]
    exact mul_le_mul_of_nonneg_left left lp
  have first := mul_le_mul_of_nonneg_left (show (1:ℝ)≤p.2 by exact_mod_cast pk)
    (show 0≤z*(Height C:ℝ) by positivity)
  linarith only [paid,saving,lin,first]

/-- Sum over all labels, including classes meeting only one side of the root. -/
theorem budget {β : ℝ} (harm : Harmonic ((N-1)/3)≤β) (lo : 290≤N) (hi : N≤698) (hc : (c:ℤ)∈Ground N)
    (inside : ∀ S∈F,S⊆Ground N) (ap : ∀ S∈F,IsAP S)
    (root : Rooted F c) (long : ∀ S∈F,4≤S.card) (cl : c<L)
    (hit : ∀ S∈F,∃ x∈S,(L:ℤ)≤x) (fit : Plan t s q l v) :
    (1+t)*F.card≤(APResourcePool c F).card+
      1.644*loss c L t s q+β*l*c+v*N/3 := by
  let k := (N-1)/3
  have lab : NatLabels c F⊆Finset.Icc 1 k := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨a,b⟩ := MinimumTail.label N c F inside ap root long he
    exact Finset.mem_Icc.mpr ⟨by omega,by unfold k; omega⟩
  have pos := actual_step_labels_positive c F ap root
  have pool : (∑ d∈NatLabels c F,((gcdStepPool c d (StepClass F (trueStep c) (d:ℤ))).card:ℝ))=
      (APResourcePool c F).card := by
    rw [NatLabels,Finset.sum_image (show Set.InjOn Int.toNat (↑(StepLabels F (trueStep c)) : Set ℤ) by
      intro i hi j hj he
      have := pos i hi
      have := pos j hj
      omega)]
    refine Eq.trans (b:=∑ d∈StepLabels F (trueStep c),
      ((gcdStepPool c d (StepClass F (trueStep c) d)).card:ℝ)) ?_ ?_
    · apply Finset.sum_congr rfl
      intro d hd
      rw [Int.toNat_of_nonneg (pos d hd).le]
    exact_mod_cast sum_stepPool_card c F (trueStep c) pos
  obtain ⟨_,lp,_,_,_,_,_,_,_,_,vp,_⟩ := id fit
  have ls : 0≤loss c L t s q := le_max_left _ _
  have sum := (Finset.sum_le_sum (s:=NatLabels c F) (fun d hd =>
    single hi hc inside ap root long cl hit fit (Finset.mem_Icc.mp (lab hd)).1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg lab (by intro d _ _;positivity))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sum_nat_class_card c F ap root,pool,
    Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at sum
  have inv : (∑ d∈Finset.Icc 1 k,(1:ℝ)/(d:ℝ)^2)≤1.644 := by
    rw [show Finset.Icc 1 k=insert 1 (Finset.Icc 2 k) from by
      ext d; simp only [Finset.mem_insert,Finset.mem_Icc]; unfold k; omega,
      Finset.sum_insert (by simp)]
    norm_num only [Nat.cast_one,one_pow,div_one]
    linarith only [OutsideTailBound.reciprocal (N:=k) (by unfold k; omega) (by unfold k; omega)]
  have size : 3*(k:ℝ)≤N := by exact_mod_cast (show 3*k≤N by unfold k;omega)
  change (1+t)*F.card-((APResourcePool c F).card:ℝ)≤_+l*c*Harmonic k+_ at sum
  linarith only [sum,mul_le_mul_of_nonneg_left inv ls,
    mul_le_mul_of_nonneg_left harm (show 0≤l*(c:ℝ) by positivity),
    mul_le_mul_of_nonneg_left size vp]

end
end JSP233.GradeColumn
