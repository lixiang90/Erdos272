module

public import Erdos272.Graded.N400.GradeRebate
public import Erdos272.Graded.N400.GradeOutside
public import Erdos272.Graded.N400.GradeAvoiders
public import Erdos272.Counting.N67702.ReaddedShort67702

@[expose] public section
namespace JSP233.GradeColumn
open StarCompletion StarResources30 CrossLine30 JointResources31 PrivatePairExistence
open APGeometry APCount41 DenseDeletion40 APPrepare49 RootModel291012 ResidueRoot47
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- The same short avoider bounds the rooted crooked members and
the kernel. The reciprocal r is zero if no residue is missing. -/
def Quote (n l b c r y Q β : ℝ) : Prop :=
  ∀ t s q u v, Plan t s q u v →
    (t*(1-y)^2+r^2)*n^2/2 ≤
      (1+t)*Q+((7/4-3*y/2)*t+y-5/4+5*r/2+v/3)*n+1+t+
        t*(-3*l/2-b+c)+1.644*loss c l t s q+β*u*c

theorem actual {N c L R k : ℕ} {P T S : Finset ℤ} {F : Finset (Finset ℤ)}
    {y β : ℝ} (harm : HarmonicAbel29.Harmonic ((N-1)/3)≤β) (lo : 290≤N) (hi : N≤698) (g : Start N c L R F P T)
    (big : ∀ S∈F,(c:ℤ)∉S → 4≤S.card)
    (hs : S∈F) (miss : (c:ℤ)∉S) (small : (S.card:ℝ)≤y*N) (cap : y≤3/5)
    (hit : ∀ U∈RootPart F (c:ℤ),(U∩Outside (Ground N) c k).Nonempty) :
    Quote N L ((N:ℝ)-R) c (1/k) y ((Avoiders F (c:ℤ)).card:ℝ) β := by
  have legal := g.legal
  have hc := g.root_mem
  let A := APLarge (RootPart F (c:ℤ))
  let Q := (Avoiders F (c:ℤ)).card
  let K := (CommonKernel (Ground N) F (c:ℤ)).card
  let C := (RootPart (CrookedMembers F) (c:ℤ)).card
  have ker : (K:ℝ)≤y*N := le_trans (b:=(S.card:ℝ)) (by
    exact_mod_cast Finset.card_le_card (show CommonKernel (Ground N) F (c:ℤ)⊆S from
      fun _ hx => (Finset.mem_filter.mp hx).2 S (Finset.mem_filter.mpr ⟨hs,miss⟩))) small
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨legal.1 S hs,fun he => miss (he ▸ hc)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2≤N) legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have uy : (S.card:ℝ)+y*N+3≤2*N := by
    linarith only [small,show (290:ℝ)≤N by exact_mod_cast lo,
      mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) N)]
  have price : (C:ℝ)≤y*N*N-((y*N)^2+3*y*N)/2 := by
    dsimp only [C]
    linarith only [quad,mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr uy)]
  have stronger := RawEndpoint113.original_quarter_card_lower (by omega : 1≤N) g.near_card
  have short := ReaddedShort67702.actual_small_twoend hc g.root_left g.left_right
    g.right_ground legal (Finset.mem_sdiff.mp g.right_member).1 g.right_avoids g.right_lower
    (Finset.mem_sdiff.mp g.left_member).1 g.left_avoids g.left_upper (by
      intro S hS
      obtain ⟨mem,_,sz⟩ := actual_small_AP_member hS
      by_contra miss
      have := big S mem miss
      omega)
  have part : (F.card:ℝ)≤C+Q+A.card+(SmallAP F).card := by
    exact_mod_cast GradeAvoiders.rooted_partition (F:=F) (c:=(c:ℤ))
  have p : (F.card:ℝ)≤C+Q+A.card+(3/2)*N-(3/2)*L-((N:ℝ)-R)+c+1 := by
    linarith only [part,short]
  let W := APResourcePool c A
  have pair : (F.card:ℝ)+W.card+((N/k-1).choose 2:ℕ) ≤
      Q+(K:ℝ)+((N-1).choose 2:ℕ)+A.card := by
    exact_mod_cast GradeResidue.penalty hc legal hit
  rw [Nat.cast_choose_two (K:=ℝ) (a:=N-1),Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at pair
  have far : ∀ U∈A,∃ x∈U,(L:ℤ)≤x := by
    intro U hU
    obtain ⟨mem,root⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hU).1
    obtain ⟨x,hx⟩ := isAP_nonempty (legal.2 U mem P (Finset.mem_sdiff.mp g.right_member).1
      (fun eq => g.right_avoids (eq ▸ root)))
    exact ⟨x,(Finset.mem_inter.mp hx).1,g.right_lower _ (Finset.mem_inter.mp hx).2⟩
  intro t s q u v fit
  have sum := budget harm lo hi hc (F:=A)
    (fun U h => legal.1 U (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
    (fun _ h => (Finset.mem_filter.mp h).2.1)
    (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
    (fun _ h => (Finset.mem_filter.mp h).2.2) g.root_left far fit
  have tp := fit.1
  change (t*(1-y)^2+(1/(k:ℝ))^2)*(N:ℝ)^2/2 ≤ (1+t)*Q+_+_+_+_+_+_
  dsimp only [W] at pair
  linarith only [sum,pair,ker,GradeResidue.lower N k,stronger,
    mul_le_mul_of_nonneg_left price tp,mul_le_mul_of_nonneg_left p tp,
    mul_le_mul_of_nonneg_left stronger tp]

end
end JSP233.GradeColumn
