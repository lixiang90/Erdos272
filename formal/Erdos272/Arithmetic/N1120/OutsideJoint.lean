module

public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N1120.JointShadow
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.JointWindow
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258 PopulationBands20258
open IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7300000

theorem tiny {m : ℕ} (sm : m≤10) : Win m 1120 1159 := by
  intro N F c T lo hi legal cut
  have hit := (actual_sparse_membership.mp cut.omitter).1
  have sz := cut.size
  have hP := hit
  have room : m+1≤N := by omega
  have two : 2≤N := by omega
  have omits := cut.crooked
  have enough : (m-1)*T.card≤90 := by
    rw [sz]
    exact Nat.mul_le_mul (by omega : m-1≤9) sm
  by_cases existsP : T.Nonempty
  · let n : ℝ := (N : ℝ)
    have hn : 0≤n := Nat.cast_nonneg _
    have joint := JointShadow.five (by omega : 1000≤N) (by omega) legal
    have ap : ((Density41.APPart F).card:ℝ)≤(129/800+250001/1000000)*n^2+(776/100)*n :=
      (le_add_of_nonneg_right (by positivity)).trans joint
    have cap := TwoTransversals20258.actual_member two room legal hP existsP omits
    let s := (m-1)*T.card
    have cap' : ((CrookedMembers F).card : ℝ)≤((s : ℝ)+1)*n := by
      have h := cap.trans (Nat.mul_le_mul_left _ (Nat.sub_le N 2))
      dsimp only [n]
      exact_mod_cast h
    have paid : (s:ℝ)≤90 := by exact_mod_cast enough
    have first : 1120≤n := by dsimp only [n]; exact_mod_cast lo
    have split : ((Density41.APPart F).card : ℝ)+((CrookedMembers F).card : ℝ)=F.card :=
      by exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) IsAP
    have bound : (F.card : ℝ)≤(N.choose 2 : ℝ)+1 := by
      rw [Nat.cast_choose_two]
      change (F.card : ℝ)≤n*(n-1)/2+1
      nlinarith only [ap,cap',split,
        mul_le_mul_of_nonneg_right paid hn,mul_le_mul_of_nonneg_right first hn,sq_nonneg n,hn]
    have upper : F.card≤N.choose 2+1 := by exact_mod_cast bound
    unfold B; omega
  · have sub : F ⊆ {T} := by
      intro R hT
      apply Finset.mem_singleton.mpr
      by_contra ne
      exact existsP ((isAP_nonempty (legal.2 R hT T hP ne)).mono Finset.inter_subset_right)
    have card : F.card≤1 := by simpa using Finset.card_le_card sub
    unfold B; omega

#print axioms tiny
end JSP233.JointWindow
