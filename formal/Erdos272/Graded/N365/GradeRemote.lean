module

public import Erdos272.Graded.N365.GradeOff

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000
variable {P : Finset ℤ} {E : ℕ}

/-- An exterior point within E steps of the core. -/
def Close (E : ℕ) (S P : Finset ℤ) (d : ℤ) :=
  ∃ x∈S\P, ∃ y∈P, x-d*E≤y ∧ y≤x+d*E

/-- At the first site where the run enters the core, the preceding
site still belongs to the source. -/
private theorem enter (hd : 0<d) (hx : x∈S\P) {q : ℕ} (qp : 0<q) (low : q≤E)
    (touch : (P∩Run S (d*q) x).Nonempty) : Close E S P d := by
  obtain ⟨z,hz,best⟩ := Finset.exists_min_image _ (fun y => (y-x).natAbs) touch
  obtain ⟨zp,zr⟩ := Finset.mem_inter.mp hz
  obtain ⟨xs,xp⟩ := Finset.mem_sdiff.mp hx
  have pos : 0<d*(q:ℤ) := mul_pos hd (by omega)
  have le : d*(q:ℤ)≤d*E := mul_le_mul_of_nonneg_left (by omega) hd.le
  have r := run_at pos xs
  have xr := run_mem pos xs
  rcases lt_or_gt_of_ne (show z≠x by rintro rfl;contradiction) with l|l
  · have dz := Int.le_of_dvd (sub_pos.mpr l) (apAt_dvd_sub r zr xr)
    have prev : z+d*q∈Run S (d*q) x :=
      apAt_fill r zr xr (by omega) (by omega) (by simp)
    refine ⟨_,Finset.mem_sdiff.mpr ⟨run_subset _ _ _ prev,?_⟩,z,zp,by omega,by omega⟩
    intro mp
    have := best _ (Finset.mem_inter.mpr ⟨mp,prev⟩)
    omega
  have dz := Int.le_of_dvd (sub_pos.mpr l) (apAt_dvd_sub r xr zr)
  have prev : z-d*q∈Run S (d*q) x :=
    apAt_fill r xr zr (by omega) (by omega) (by
      rw [sub_right_comm];exact dvd_sub (apAt_dvd_sub r xr zr) dvd_rfl)
  refine ⟨_,Finset.mem_sdiff.mpr ⟨run_subset _ _ _ prev,?_⟩,z,zp,by omega,by omega⟩
  intro mp
  have := best _ (Finset.mem_inter.mpr ⟨mp,prev⟩)
  omega

def remote (a E : ℕ) := a.choose 2 -
  ∑ q∈Finset.Ico (E+1) a,(GapCore.slots a q).choose 2

private theorem distant (hp : MaximalAPCore S P) (atP : APAt d p P)
    (hx : x∈S\P) (aligned : d∣x-p) (far : ¬Close E S P d) :
    remote P.card E ≤ (GoodPairs S P x).card := by
  obtain ⟨k,hk⟩ := aligned
  let n : Normalization d (x-p) := ⟨d,1,k,atP.1,by decide,by simp,by rw [hk,mul_comm],by simp⟩
  let D := Finset.Ico (E+1) P.card
  let rows := fun q => (GapCore.line S P x n.g q).powersetCard 2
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
    obtain ⟨q,qp,cp,step⟩ := GapCore.class_of n atP aP bp lt
    by_cases ok : {a,b} ⊆ Run S (n.g*q) x
    · have both : {a,b} ⊆ GapCore.line S P x n.g q := Finset.subset_inter inc ok
      have two := (show 2≤(GapCore.line S P x n.g q).card from sz ▸ Finset.card_le_card both)
      have dim := (Nat.le_div_iff_mul_le qp).mp
        (two.trans (GapCore.line_size n (Finset.mem_sdiff.mp hx).1 atP qp cp).1)
      have high : E<q := lt_of_not_ge fun low => far
        (enter atP.1 hx qp low ⟨a,both (by simp)⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,
        Finset.mem_Ico.mpr ⟨high,by omega⟩,Finset.mem_powersetCard.mpr ⟨both,sz⟩⟩)
    · obtain ⟨xs,xp⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQ,
        outside_run_pool xs (hp.1 aP) (hp.1 bp) (by rintro rfl;exact xp aP)
          (by rintro rfl;exact xp bp) lt step ?_⟩)
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff,not_and_or] using ok
  have upper : (D.biUnion rows).card ≤ ∑ q∈D,(GapCore.slots P.card q).choose 2 := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro q hq
    have cp : IsCoprime (q:ℤ) (n.h:ℤ) := ⟨0,1,by simp [n]⟩
    have pos : 0<q := by have := (Finset.mem_Ico.mp hq).1;omega
    unfold rows
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 (GapCore.line_size n (Finset.mem_sdiff.mp hx).1 atP pos cp).1
  have total := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_powersetCard] at total
  unfold remote
  unfold D at upper total
  omega

theorem remote_bound (hp : MaximalAPCore S P) (atP : APAt d p P)
    (aligned : S⊆line S d p) (far : ¬Close E S P d) :
    (S\P).card*remote P.card E≤(Pool S).card := by
  apply le_trans _ (Finset.card_le_card (point_union_subset S P))
  rw [Finset.card_biUnion (point_triples_disjoint S P)]
  refine le_trans (by simp : (S\P).card*remote P.card E≤∑ _x∈S\P,remote P.card E)
    (Finset.sum_le_sum ?_)
  intro x hx
  rw [point_triples_card (Finset.mem_sdiff.mp hx).2]
  exact distant hp atP hx (Finset.mem_filter.mp (aligned (Finset.mem_sdiff.mp hx).1)).2 far

end
end JSP233.GradeOrbit
