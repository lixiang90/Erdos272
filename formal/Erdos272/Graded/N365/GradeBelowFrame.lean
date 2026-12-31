module

public import Erdos272.Graded.N365.GradeBelowFacing
public import Erdos272.Graded.N400.GradeEnvelope

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 APGeometry APCount41 APClasses88404
open GradeEscape GradeEnvelope FamilyReflect43 RootModel291012
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {d : ℤ}

private theorem mirror (h : Shared F d (topSize N)) :
    Shared (Family N F) (Point N d) (topSize N) := by
  intro S hs size
  obtain ⟨mem,cr⟩ := Finset.mem_filter.mp hs
  exact (mem_set N S d).mp (h (FamilyReflect43.Set N S) (Finset.mem_filter.mpr
    ⟨(mem_family N F S).mp mem,fun ap => cr ((set_isAP_iff N S).mp ap)⟩)
      (by rwa [set_card]))

/-- No exceptional twelfth step is needed at the top of the new window. -/
theorem spacing (lo : 339≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F d (topSize N)) :
    ∀ S∈escapes F d, Step S≤11 := by
  intro S hs
  obtain ⟨m,ap⟩ := Finset.mem_filter.mp hs
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp m
  obtain ⟨_,b,rep⟩ := actual_step ap
  have len := Finset.card_pos.mpr (isAP_nonempty ap)
  have span := apAt_card_span (N:=(N:ℤ)) rep (isAP_nonempty ap)
    (by rw [←StarBoundConcrete30.ground_eq_Icc]; exact law.1 S mem)
  by_contra! high
  have prod := mul_le_mul_of_nonneg_right (show (12:ℤ)≤Step S by omega)
    (show 0≤(S.card:ℤ)-1 by omega)
  exact out (retained lo hi law bad root S mem (by omega))

/-- Endpoints of the avoiding progressions after a possible reflection.
Both endpoint witnesses and the unrounded profile are retained. -/
structure Frame (N c L R : ℕ) (F : Finset (Finset ℤ)) (P T : Finset ℤ) : Prop where
  start : Start N c L R F P T
  common : Shared F c (topSize N)
  facing : GradeCross.Facing N F c
  span : L+lower N≤N+1
  strides : ∀ S∈escapes F c, Step S≤11
  missed : (Omitted N c F).card<cap N
  shape : profile N c L R F
  distance : L-c≤180
  intervals : (StepAP (escapes F c) 1).card≤(L-c)*(N-R+1)

theorem frame (lo : 339≤N) (hi : N≤399) (g : Start N c L R F P T)
    (bad : B N<F.card) (root : Shared F c (topSize N)) : Frame N c L R F P T := by
  have full := minimum (by omega) hi g.legal bad root
  have hp := (Finset.mem_sdiff.mp g.right_member).1
  have len := full P (Finset.mem_filter.mpr ⟨hp,g.right_avoids⟩)
  have sub : P⊆Finset.Icc (L:ℤ) (N:ℤ) := fun x hx =>
    Finset.mem_Icc.mpr ⟨g.right_lower x hx,((mem_ground N x).mp (g.legal.1 P hp hx)).2⟩
  have num := Finset.card_le_card sub
  rw [Int.card_Icc] at num
  have minL : 31≤lower N := by unfold lower; split_ifs <;> omega
  have span : L+lower N≤N+1 := by omega
  have few : (Omitted N c F).card<cap N := by
    apply lt_of_le_of_lt _ (count (by omega) hi g.root_mem g.legal bad root).1
    apply Finset.card_le_card
    intro S hs
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hs
    obtain ⟨m,b,_⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,b⟩,out⟩
  have steps := spacing lo hi g.legal bad root
  have form := GradeEnvelope.shape (by omega) (by omega) g (by omega)
    (fun S hs => (by decide : 4≤31).trans (minL.trans (full S hs)))
  refine ⟨g,root,orientation lo hi g.root_mem g.legal bad root,span,steps,few,form,?_,intervals g⟩
  by_contra! high
  have big : (181:ℝ)≤↑(L-c) := by exact_mod_cast (show 181≤L-c by omega)
  have left : (339:ℝ)≤N := by exact_mod_cast lo
  have right : (N:ℝ)≤399 := by exact_mod_cast hi
  have cheap : factor N≤10 := by unfold factor; split_ifs <;> omega
  have paid : (Omitted N c F).card≤10*N := few.le.trans (Nat.mul_le_mul_right _ cheap)
  apply gap_impossible (q:=10) (r:=399/181) (by omega) g steps form (by omega) (by omega)
    (by exact_mod_cast paid) (by linarith only [big,right]) _ (by norm_num)
  constructor <;> linarith only [left,big]

theorem prepare (lo : 339≤N) (hi : N≤399) (hd : d∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F d (topSize N)) :
    ∃ H : Finset (Finset ℤ),∃ c L R : ℕ,∃ P T : Finset ℤ,
      ((H=F ∧ (c:ℤ)=d) ∨ (H=Family N F ∧ (c:ℤ)=Point N d)) ∧
      H.card=F.card ∧ Frame N c L R H P T := by
  have many := progressions (by omega) hi hd law bad root
  have need := Nat.mul_le_mul lo (show 64≤N-275 by omega)
  obtain ⟨H,c,L,R,P,T,copy,card,g⟩ := prepare_of_many hd law bad
    (fun S hs small => retained lo hi law bad root S hs (by omega))
    (orientation lo hi hd law bad root) (by omega)
  refine ⟨H,c,L,R,P,T,copy,card,frame lo hi g (by omega) ?_⟩
  rcases copy with ⟨eq,r⟩|⟨eq,r⟩
  · rwa [eq,r]
  rw [eq,r]
  exact mirror root

end JSP233.GradeBelow
