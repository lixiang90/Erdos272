module

public import Erdos272.Graded.N318.GradeChartTest
public import Erdos272.Graded.N400.GradePosition

@[expose] public section
namespace JSP233.GradeChart
open StarCompletion StarResources30 CrossLine30 JointResources31 HarmonicAbel29
open LowSteps32 APGeometry AffineLine30 StaircaseGeometry StaircaseCertificate
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {a t u v N c L : ℕ} {F : Finset (Finset ℤ)}

/-- A bound on the ratio c/L forces an extra empty column even at
the exact integer breakpoint. The left extension has at most c-1 sites. -/
private theorem gap {d h w : ℕ} (_pos : 0<d) (valid : 1≤a ∧ a≤1000)
    (ratio : 1000*c≤a*L) (cl : c<L) (left : h*d≤c-1)
    (right : L≤c+w*d) (cp : 0<c) : skip a h≤w := by
  by_cases top : a=1000
  · subst a
    have : w≠0 := by intro eq;rw [eq,zero_mul] at right;omega
    simp [skip]; omega
  have extra : h*d<c := by omega
  have low := Nat.mul_lt_mul_of_pos_left extra (show 0<1000-a by omega)
  rw [Nat.sub_mul 1000 a c] at low
  have bd := Nat.mul_le_mul_left a right
  rw [Nat.mul_add] at bd
  have kk : (1000-a)*h*d<w*a*d := by
    have : a*c≤1000*c := Nat.mul_le_mul_right _ valid.2
    rw [Nat.mul_assoc,Nat.mul_comm w a,Nat.mul_assoc a]
    omega
  exact (Nat.div_lt_iff_lt_mul valid.1).mpr (Nat.lt_of_mul_lt_mul_right kk)

private theorem single {d : ℕ} (hi : N≤338) (hc : (c:ℤ)∈Ground N)
    (inside : ∀ S∈F,S⊆Ground N) (ap : ∀ S∈F,IsAP S)
    (root : Rooted F c) (long : ∀ S∈F,4≤S.card) (cl : c<L)
    (hit : ∀ S∈F,∃ x∈S,(L:ℤ)≤x) (why : Good (a,t,u,v)) (validD : 1≤a ∧ a≤1000)
    (ratio : 1000*c≤a*L)
    (pos : 0<d) :
    let U := StepClass F (trueStep c) (d:ℤ)
    (1000+t)*U.card ≤ 1000*(gcdStepPool c d U).card+u*((c-1)/d)+v := by
  have dz : (0:ℤ)<d := by exact_mod_cast pos
  obtain ⟨C,eq,valid,bounds⟩ := actual_class_coordinates N c F inside ap root long hc d pos
  have far (p : ℕ×ℕ) (hp : p∈C) : (L:ℤ)≤c+p.2*(d:ℤ) := by
    have member : mapSet c d (Window p.1 p.2)∈StepClass F (trueStep c) (d:ℤ) := by
      rw [←eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)
    obtain ⟨x,hx,ge⟩ := hit _ (Finset.mem_filter.mp member).1
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    unfold affine at ge
    linarith only [ge,mul_le_mul_of_nonneg_left (mem_window _ _ _ |>.mp hz).2 dz.le]
  have leftEnd : Height C*d≤leftCapacity c := (Nat.le_div_iff_mul_le pos).mp
    (Finset.sup_le fun p hp => (Nat.le_div_iff_mul_le pos).mpr (bounds p hp).1)
  have b : Width C*d≤rightCapacity N c := (Nat.le_div_iff_mul_le pos).mp
    (Finset.sup_le fun p hp => (Nat.le_div_iff_mul_le pos).mpr (bounds p hp).2)
  unfold leftCapacity at leftEnd
  have leftEnd : Height C*d≤c-1 := by omega
  unfold rightCapacity at b
  have := (mem_ground _ _).mp hc
  dsimp only
  rw [←eq,mapFamily_card _ _ dz,family_card,gcdStepPool_mapFamily_card _ _ dz]
  rcases C.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  have skippedAt (p) (hp : p∈C) : skip a (Height C)≤p.2 :=
    gap pos validD ratio cl leftEnd (by exact_mod_cast far p hp) (by omega)
  obtain ⟨p,hp⟩ := ne
  have high := Finset.le_sup (f:=Prod.snd) hp
  have start : 3≤Height C+Width C := (valid p hp).trans
    (Nat.add_le_add (Finset.le_sup (f:=Prod.fst) hp) high)
  have total : Height C+Width C≤337 := by
    have := Nat.le_mul_of_pos_right (Height C+Width C) pos
    rw [Nat.add_mul] at this
    omega
  have price := charge ⟨p,hp⟩ valid skippedAt (why _ _ start total ((skippedAt _ hp).trans high))
  exact price.trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le pos).mpr leftEnd)) _) _)

def divisors (c k : ℕ) := ∑ d∈Finset.Icc 1 k,(c-1)/d

theorem budget {β : ℝ} (hi : N≤338) (hc : (c:ℤ)∈Ground N)
    (inside : ∀ S∈F,S⊆Ground N) (ap : ∀ S∈F,IsAP S)
    (root : Rooted F c) (long : ∀ S∈F,4≤S.card) (cl : c<L)
    (hit : ∀ S∈F,∃ x∈S,(L:ℤ)≤x) (why : Good (a,t,u,v)) (validD : 1≤a ∧ a≤1000)
    (ratio : 1000*c≤a*L)
    (bound : (divisors c ((N-1)/3):ℝ)≤β*c) :
    (1+(t:ℝ)/1000)*F.card ≤ (APResourcePool c F).card+β*(u/1000)*c+v/1000*N/3 := by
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
  have sum (d) (hd : d∈NatLabels c F) :
      (1000+(t:ℝ))*(StepClass F (trueStep c) (d:ℤ)).card-
        1000*(gcdStepPool c d (StepClass F (trueStep c) (d:ℤ))).card ≤
        (u:ℝ)*((c-1)/d:ℕ)+v := by
    rw [sub_le_iff_le_add']
    have q := single hi hc inside ap root long cl hit why validD ratio (Finset.mem_Icc.mp (lab hd)).1
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_assoc] using
      (Nat.cast_le (α:=ℝ)).mpr q
  have all := (Finset.sum_le_sum sum).trans
    (Finset.sum_le_sum_of_subset_of_nonneg lab (by intro d _ _;positivity))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_nat_class_card c F ap root,pool,
    Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] at all
  have size : 3*(k:ℝ)≤N := by exact_mod_cast (show 3*k≤N by unfold k;omega)
  unfold divisors at bound
  rw [Nat.cast_sum] at bound
  linarith only [all,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_left size (Nat.cast_nonneg (α:=ℝ) v)]

end
end JSP233.GradeChart
