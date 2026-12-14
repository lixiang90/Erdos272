module

public import Erdos272.Core.N712.GapCorePeriod

@[expose] public section
namespace JSP233.GapCore
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CoreNormal200000 CorePairHull200000 PairPool200000 RunTrace200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def slots (a q : ℕ) := (a+q-1)/q
def cost (a e h q : ℕ) :=
  if h=1 then (if 3≤q then (slots a q).choose 2 else 0)
  else if h=2 then (if 2∣q then 0 else (min (slots a q) (e+1)).choose 2)
  else (min (slots a q) (e/2+1)).choose 2

def sumCost (a e h : ℕ) := ∑ q∈Finset.Ico 1 a,cost a e h q

def away (a e : ℕ) := a.choose 2 - max (sumCost a e 1) (max (sumCost a e 2) (sumCost a e 3))

variable {S P : Finset ℤ} {d p x : ℤ}

private theorem line_cost (n : Normalization d (x-p)) (hp : MaximalAPCore S P)
    (atP : APAt d p P) (hx : x∈S \ P) {e : ℕ} (few : (S \ P).card≤e)
    (absent : n.h=1 → (line S P x n.g 2).card≤1)
    {q : ℕ} (pos : 0<q) (cp : IsCoprime (q:ℤ) (n.h:ℤ)) :
    (line S P x n.g q).card.choose 2 ≤ cost P.card e n.h q := by
  obtain ⟨size,used⟩ := line_size n (Finset.mem_sdiff.mp hx).1 atP pos cp
  replace used := used.trans few
  change (line S P x n.g q).card ≤ slots P.card q at size
  unfold cost
  split
  · next one =>
    split
    · exact Nat.choose_le_choose 2 size
    next small =>
    have onePoint : (line S P x n.g q).card≤1 := by
      rcases (show q=1 ∨ q=2 by omega) with rfl|rfl
      · have eq : n.g*1=d := by simpa only [one,Nat.cast_one,one_mul,mul_one] using n.step_eq.symm
        have disj := same_step_run_disjoint_core hp atP hx
        simp only [line,Nat.cast_one,eq,Finset.disjoint_iff_inter_eq_empty.mp disj,Finset.card_empty]
        decide
      exact absent one
    exact le_of_eq (Nat.choose_eq_zero_of_lt (by omega))
  split
  · next two =>
    rw [two] at cp used
    have odd : ¬2∣q := by
      intro eq
      have bad := cp.symm.isUnit_of_dvd (by exact_mod_cast eq : ((2:ℕ):ℤ) ∣ (q:ℤ))
      norm_num [Int.isUnit_iff] at bad
    rw [ite_eq_right odd]
    exact Nat.choose_le_choose 2 (le_min size (by omega))
  next no =>
    have high : 3≤n.h := by have := n.h_pos;omega
    have lim := (Nat.mul_le_mul_left ((line S P x n.g q).card-1)
      (show 2≤n.h-1 by omega)).trans used
    exact Nat.choose_le_choose 2 (le_min size (by omega))

/-- Split by the primitive step of a covered triple. Each step charges at
most the pairs in one trace of the core. -/
theorem away_bound (n : Normalization d (x-p)) (hp : MaximalAPCore S P)
    (atP : APAt d p P) (hx : x∈S \ P) {e : ℕ} (few : (S \ P).card≤e)
    (absent : n.h=1 → (line S P x n.g 2).card≤1) :
    away P.card e ≤ (GoodPairs S P x).card := by
  classical
  let D := (Finset.Ico 1 P.card).filter fun q : ℕ => IsCoprime (q:ℤ) (n.h:ℤ)
  let rows := fun q => (line S P x n.g q).powersetCard 2
  have sub : P.powersetCard 2 ⊆ GoodPairs S P x ∪ D.biUnion rows := by
    intro Q hQ
    obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp hQ
    obtain ⟨a,b,lt,eq⟩ : ∃ a b : ℤ,a<b ∧ Q={a,b} := by
      obtain ⟨i,j,ne,pair⟩ := Finset.card_eq_two.mp sz
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨i,j,h,pair⟩
      exact ⟨j,i,h,pair.trans (Finset.pair_comm ..)⟩
    subst Q
    obtain ⟨aP,bP⟩ := Finset.insert_subset_iff.mp inc
    have bp := Finset.singleton_subset_iff.mp bP
    obtain ⟨q,qp,cp,step⟩ := class_of n atP aP bp lt
    by_cases ok : {a,b} ⊆ Run S (n.g*q) x
    · have both : {a,b} ⊆ line S P x n.g q := Finset.subset_inter inc ok
      have two := (show 2≤(line S P x n.g q).card from sz ▸ Finset.card_le_card both)
      have dim := (Nat.le_div_iff_mul_le qp).mp
        (two.trans (line_size n (Finset.mem_sdiff.mp hx).1 atP qp cp).1)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨qp,by omega⟩,cp⟩,
        Finset.mem_powersetCard.mpr ⟨both,sz⟩⟩)
    · obtain ⟨xs,xp⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQ,
        outside_run_pool xs (hp.1 aP) (hp.1 bp) (by rintro rfl;exact xp aP)
          (by rintro rfl;exact xp bp) lt step ?_⟩)
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff,not_and_or] using ok
  have upper : (D.biUnion rows).card ≤ sumCost P.card e n.h := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)))
    intro q hq
    obtain ⟨mem,cp⟩ := Finset.mem_filter.mp hq
    unfold rows
    rw [Finset.card_powersetCard]
    exact line_cost n hp atP hx few absent (Finset.mem_Ico.mp mem).1 cp
  have total := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_powersetCard] at total
  unfold away
  rcases eq_or_ne n.h 1 with o|o
  · rw [o] at upper;omega
  rcases eq_or_ne n.h 2 with v|v
  · rw [v] at upper;omega
  have eq : sumCost P.card e n.h=sumCost P.card e 3 := by
    simp [sumCost,cost,o,v]
  rw [eq] at upper
  omega

#print axioms away_bound
end
end JSP233.GapCore
