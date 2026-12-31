module

public import Erdos272.Graded.N365.GradeBelowBranch
import all Erdos272.Graded.N365.GradeBelowShadow
import all Erdos272.Graded.N400.GradeShared

@[expose] public section
namespace JSP233.GradeBranch
open StarCompletion PrivatePairExistence IntrinsicTriples208 SparseSmall39
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill (fits grid)
open APShadowCapacity16858
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {N d h : ℕ} {c : ℤ} {F : Finset (Finset ℤ)} {T : Finset ℤ}

open GradeBelow

noncomputable def brief (F : Finset (Finset ℤ)) (d : ℕ) :=
  (F.filter IsAP).filter fun S => S.card≤d

noncomputable def pairs (F : Finset (Finset ℤ)) := (brief F 4).filter fun S => S.card=2

/-- Charge two-point members by their actual count. At every larger
length an avoiding transversal gives a second prescribed point. -/
theorem lines (law : Legal (Ground N) F) (small : ∀ S∈F,S.card≤4 → c∈S)
    (mem : T∈F) (out : c∉T) : (brief F 4).card≤(pairs F).card+T.card*9 := by
  let A := (brief F 4).filter fun S => ¬S.card=2
  have data (S) (hs : S∈A) : IsAP S ∧ c∈S ∧ S.card∈Finset.Icc 3 4 ∧ (S∩T).Nonempty := by
    obtain ⟨m,ne⟩ := Finset.mem_filter.mp hs
    obtain ⟨ap,len⟩ := Finset.mem_filter.mp m
    obtain ⟨hf,h⟩ := Finset.mem_filter.mp ap
    have hit := small S hf len
    have meet := isAP_nonempty (law.2 S hf T mem (by rintro rfl;exact out hit))
    obtain ⟨x,hx⟩ := meet
    obtain ⟨sx,tx⟩ := Finset.mem_inter.mp hx
    have sz : 1<S.card := by
      by_contra! k
      exact out ((Finset.card_le_one.mp k _ sx _ hit) ▸ tx)
    exact ⟨h,hit,Finset.mem_Icc.mpr ⟨by omega,len⟩,⟨x,Finset.mem_inter.mpr ⟨sx,tx⟩⟩⟩
  have part : (pairs F).card+A.card=(brief F 4).card := Finset.card_filter_add_card_filter_not _
  rw [←part]
  apply Nat.add_le_add_left
  let row (x : ℤ) (i : ℕ) := A.filter fun S => x∈S ∧ S.card=i
  have bound (x) (hx : x∈T) (i : ℕ) : (row x i).card≤ i.choose 2 := by
    have hit (S) (hs : S∈row x i) : IsAP S ∧ c∈S ∧ x∈S ∧ i≤S.card ∧ S.card≤ i := by
      obtain ⟨mem,left,eq⟩ := Finset.mem_filter.mp hs
      exact ⟨(data S mem).1,(data S mem).2.1,left,eq.ge,eq.le⟩
    have ne : c≠x := fun e => out (e.symm ▸ hx)
    rw [←Nat.mul_one (i.choose 2),show 1=i+1-i by omega]
    rcases lt_or_gt_of_ne ne with h|h
    · exact GradeShared.progressions h hit
    apply GradeShared.progressions h
    intro S hs
    obtain ⟨ap,a,b,sz⟩ := hit S hs
    exact ⟨ap,b,a,sz⟩
  have cover : A⊆T.biUnion (fun x => (Finset.Icc 3 4).biUnion (row x)) := by
    intro S hs
    obtain ⟨_,_,sz,x,hx⟩ := data S hs
    obtain ⟨mem,inside⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x,inside,Finset.mem_biUnion.mpr
      ⟨S.card,sz,Finset.mem_filter.mpr ⟨hs,mem,rfl⟩⟩⟩
  apply (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans _)
  rw [show (9:ℕ)=∑ i∈Finset.Icc 3 4,i.choose 2 by decide,←smul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun x hx =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => bound x hx i)

theorem meet (law : Legal (Ground N) F) (small : ∀ S∈F,S.card≤4 → c∈S)
    {R : Finset ℤ} (mem : T∈F) (out : c∉T) (mr : R∈F) (other : c∉R) :
    (pairs F).card≤(T∩R).card := by
  have sub : pairs F⊆(T∩R).image (fun y : ℤ => ({c,y} : Finset ℤ)) := by
    intro S hs
    obtain ⟨m,sz⟩ := Finset.mem_filter.mp hs
    obtain ⟨ap,len⟩ := Finset.mem_filter.mp m
    have hf := (Finset.mem_filter.mp ap).1
    have hit := small S hf len
    have cut (U) (hu : U∈F) (no : c∉U) : ∃ y∈U,S={c,y} := by
      obtain ⟨y,hy⟩ := isAP_nonempty (law.2 S hf U hu (by rintro rfl;exact no hit))
      obtain ⟨sy,uy⟩ := Finset.mem_inter.mp hy
      have ne : c≠y := by rintro rfl;exact no uy
      refine ⟨y,uy,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl <;> assumption
      simp [sz,ne]
    obtain ⟨y,yt,e⟩ := cut T mem out
    obtain ⟨z,zr,k⟩ := cut R mr other
    have h : z∈({c,y} : Finset ℤ) := by rw [←e,k];simp
    rcases Finset.mem_insert.mp h with rfl|h
    · contradiction
    have eq := Finset.mem_singleton.mp h
    exact Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr ⟨yt,by rwa [←eq]⟩,e.symm⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem trimBy {p b : ℕ} (lo : 62≤N) (law : Legal (Ground N) F) (hp : p+(N+1)/2≤h)
    (bound : (brief F d).card≤b) :
    6000000*(h*F.card+GradeFresh.used (CrookedMembers F)) ≤
      grid N d h p+6000000*p*(StepAP F 1).card+
       6000000*h*((CrookedMembers F).card+b) := by
  let A := (F.filter IsAP).filter fun S => S.card≤d
  let G := F\A
  have sub : G⊆F := Finset.sdiff_subset
  have legal : Legal (Ground N) G :=
    ⟨fun S hs => law.1 S (sub hs),fun S hs U hu => law.2 S (sub hs) U (sub hu)⟩
  have long (x) (S) (hs : S∈StepAP G x) : d<S.card := by
    have inG := subset G x hs
    exact lt_of_not_ge fun sz => (Finset.mem_sdiff.mp inG).2
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub inG,is_ap hs⟩,sz⟩)
  have width := steps_in_ground lo
  have aps := actual_AP_partition (k:=d) (by omega) legal steps width (fun x _ => long x)
  rw [←compact_tail_eq (a:=40) (by omega) width] at aps
  have split : (F.filter IsAP).card+(CrookedMembers F).card=F.card :=
    Finset.card_filter_add_card_filter_not _
  have cover : F.filter IsAP⊆A∪G.filter IsAP := by
    intro S hs
    by_cases e : S∈A
    · exact Finset.mem_union_left _ e
    obtain ⟨mem,ap⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem,e⟩,ap⟩)
  have keeps : CrookedMembers F⊆G := by
    intro S hs
    obtain ⟨hf,notap⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_sdiff.mpr ⟨hf,fun e =>
      notap (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2⟩
  have keep : StepAP G 1⊆StepAP F 1 := Finset.filter_subset_filter _ sub
  have cost := (GradeBelow.shadow lo legal hp long).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card keep)) _)
  have fee := Finset.sum_le_sum_of_subset (f:=fun S => (Pool S).card) keeps
  unfold grid GradeFresh.used
  apply GradeBelow.combine split ((Finset.card_le_card cover).trans (Finset.card_union_le ..)) bound _ cost fee
  omega

end JSP233.GradeBranch
