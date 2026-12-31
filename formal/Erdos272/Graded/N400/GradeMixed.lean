module

public import Erdos272.Graded.N400.GradeLight
import all Erdos272.Graded.N400.GradeLight

@[expose] public section
namespace JSP233.GradeFresh
open StarCompletion PrivatePairExistence FirstSparseCut20258 SparseSmall39 AnchorCompletion38
open GradeWindow GradeMass GradeBlock Density41 DenseDeletion40 IntrinsicTriples208
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {N m b s k l w u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P Q : Finset ℤ}

def stopAt (n : ℕ) := if n≤336 then 25 else 27
private def weight (n : ℕ) := if n≤336 then 174 else 202

/-- A large population without a prescribed root. Varying the length
by two keeps the initial interval price below the single-member floor. -/
theorem nine (lo : 186≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) : 9*N<(before F (stopAt N)).card := by
  have tab : (List.range' 186 214).all (fun n => decide
      (CenterFill.fits n n 1 (weight n) 0 (9*n*weight n)))=true := by
    iterate 10 (apply chunk 20; · as_aux_lemma => decide +kernel)
    decide +kernel
  have fit : CenterFill.fits N N 1 (weight N) 0 (9*N*weight N) :=
    of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  have fee : weight N≤UniformNumeric84364.value (stopAt N) := by
    unfold weight stopAt
    split <;> decide +kernel
  by_contra! few
  apply bad.not_ge
  apply CenterFill.upper le_rfl le_rfl (by omega : 62≤N) law fit (fun _ two => two)
    (by unfold weight; split <;> omega)
  intro A sub
  have point (S) (hs : S∈A) : weight N≤(Pool S).card+(if S.card<stopAt N then weight N else 0) := by
    split
    · omega
    next h =>
      obtain ⟨mem,non⟩ := Finset.mem_filter.mp (sub hs)
      rw [Nat.add_zero]
      exact UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S mem) non
        (by unfold stopAt; split <;> omega) (by unfold stopAt; split <;> omega) (le_of_not_gt h) fee
  have sum := Finset.sum_le_sum point
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul] at sum
  rw [Nat.zero_mul,Nat.add_zero,Nat.mul_comm (weight N)]
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans few)) _)

/-- Any short witness, even an AP, forces many short non-AP witnesses. -/
theorem replaceShort (lo : 186≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (ht : T∈F) (miss : c∉T) (small : T.card≤8) :
    N+44<(early F c (stopAt N)).card := by
  have d := (MixedOmitter20258.actual_degree law ht miss).trans
    (degreeBudget_mono N small)
  have h := degreeBudget_closed N 8 (by omega) (by omega)
  rw [show Nat.choose 8 2 = 28 by decide] at h
  have cover : before F (stopAt N)⊆RootPart (CrookedMembers F) c∪early F c (stopAt N) := by
    intro S hs
    obtain ⟨mem,len⟩ := Finset.mem_filter.mp hs
    by_cases hit : c∈S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,hit⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,hit⟩,(Finset.mem_filter.mp mem).2⟩,len⟩)
  have := (nine lo hi law bad).trans_le ((Finset.card_le_card cover).trans (Finset.card_union_le ..))
  omega

def Miss (F : Finset (Finset ℤ)) (n b : ℕ) :=
  ∀ x∈Ground n, ∃ Q∈F,x∉Q ∧ Q.card≤b

theorem shortCut (lo : 288≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : Miss F N b) (top : b≤8) :
    ∃ m c T, Cut N F m c T ∧ m<stopAt N := by
  have many (x) (g : x∈Ground N) : ∃ S∈SparseCrooked N 12 F,x∉S ∧ S.card<stopAt N := by
    obtain ⟨V,v,h,sz⟩ := miss x g
    have count := replaceShort (by omega) hi law bad v h (sz.trans top)
    obtain ⟨S,hs⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt count)
    obtain ⟨s,len⟩ := Finset.mem_filter.mp hs
    obtain ⟨s,non⟩ := Finset.mem_filter.mp s
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp s
    exact ⟨S,actual_sparse_membership.mpr ⟨mem,non,by unfold stopAt at len; split at len <;> omega⟩,
      out,len⟩
  have no : ¬∃ x∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → x∈S := by
    rintro ⟨x,g,root⟩
    obtain ⟨S,hs,out,_⟩ := many x g
    obtain ⟨mem,non,sz⟩ := actual_sparse_membership.mp hs
    exact out (root S (Finset.mem_sdiff.mpr ⟨mem,fun h =>
      (not_lt_of_ge sz) (Finset.mem_filter.mp h).2.2⟩) non)
  obtain ⟨m,x,V,cut⟩ := FiniteCuts19227.first (by omega) law bad no
  obtain ⟨S,hs,out,len⟩ := many x cut.ground
  exact ⟨m,x,V,cut,(cut.minimum S hs out).trans_lt len⟩

private theorem reduce (low : m≤26) (ok : cleared N 26 k l w u) : cleared N m k l w u := by
  have pay : GradeTwice.budget N (l-2) m w≤GradeTwice.budget N (l-2) 26 w := by
    unfold GradeTwice.budget GradeTwice.extra GradeTwice.fixed
    dsimp only
    gcongr with i
    unfold GradeTwice.allowance
    gcongr
  unfold cleared CenterFill.fits at *
  exact ⟨ok.1,le_trans (by gcongr) ok.2⟩

/-- Split only the family meeting J. Here Q can be an AP and the
secondary witnesses do not need to come from the crooked subfamily. -/
private theorem splitCover {J : Finset ℤ} {d : ℕ} (lo : 62≤N) (hi : N≤399)
    (law : Legal (Ground N) F) (bad : B N<F.card) (miss : Miss F N b) (top : b≤8)
    (cov : Cover N F J d) (hq : Q∈F) (size : Q.card≤b) (len : J.card≤s) (sb : s≤b) :
    mass F≤GradeMass.joint (N-41) b s b (J∩Q).card+d := by
  have met (S) (hs : S∈F) := meets_of_mem law hs
    (SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) hs)
  let A := F.filter fun V => (V∩J).Nonempty
  have sub : A⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) A :=
    ⟨fun V h => law.1 V (sub h),fun S h V v => law.2 S (sub h) V (sub v)⟩
  have cost : mass A≤GradeMass.joint (N-41) b s b (J∩Q).card := by
    apply (lowRate lo hi (by omega : b≤9)).split le_rfl le_rfl leg cov.inside (law.1 Q hq)
      (fun _ h => (Finset.mem_filter.mp h).2) (fun V hv => met Q hq V (sub hv)) len size (by omega)
    intro x hx
    obtain ⟨V,hv,out,small⟩ := miss x (cov.inside (Finset.mem_inter.mp hx).1)
    exact ⟨V,law.1 V hv,out,small,fun W h => met V hv W (sub h)⟩
  unfold mass
  rw [←Finset.sum_filter_add_sum_filter_not F (fun V => (V∩J).Nonempty)]
  exact Nat.add_le_add cost cov.cost

def plain (n b s : ℕ) := ((b-1)*s+1)*n+318*s

private theorem ordinary (lo : 62≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : Miss F N b) (top : b≤8)
    (hp : P∈F) (ne : P.Nonempty) (size : P.card≤s) (sb : s≤b) :
    mass F≤plain N b s := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨Q,hq,out,q⟩ := miss x (law.1 P hp hx)
  have bound := splitCover lo hi law bad miss top (exact_cover law hp ⟨x,hx⟩) hq q size sb
  have hit := isAP_nonempty (law.2 P hp Q hq (by rintro rfl; exact out hx))
  have one : 1≤(P∩Q).card := Finset.card_pos.mpr hit
  have lt : (P∩Q).card<s := lt_of_lt_of_le (Finset.card_lt_card
    (show P∩Q ⊂ P from ⟨Finset.inter_subset_left,fun h => out (Finset.mem_inter.mp (h hx)).2⟩)) size
  let j := (P∩Q).card
  have gap : j*b+(s-j)*(b-j)≤(b-1)*s+1 := by
    nlinarith only [Nat.mul_le_mul_left (j-1) (show 1≤s-j by omega),
      show j-1+1=j by omega, show s-j+j=s by omega, show b-j+j=b by omega,show b-1+1=b by omega]
  apply bound.trans
  unfold GradeMass.joint rows plain
  rw [Nat.sub_add_cancel (by omega : 41≤N),Nat.add_zero]
  apply (Nat.add_le_add (Nat.sub_le ..) (Nat.sub_le ..)).trans
  nlinarith only [Nat.mul_le_mul_right N gap,show s-j+j=s by omega]

/-- Two members through c that meet the same site of a short omitter
give an intersection which that omitter necessarily splits. -/
theorem commonCost (lo : 62≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (miss : Miss F N b) (top : b≤8) (sb : s≤b)
    (hc : c∈Ground N) (root : ∀ S∈before F (s+1),c∈S)
    (many : b<(before F (s+1)).card) : mass F≤ceiling N b s := by
  let A := before F (s+1)
  have sub : A⊆CrookedMembers F := Finset.filter_subset _ _
  have inc := sub.trans (show CrookedMembers F⊆F from Finset.filter_subset _ _)
  obtain ⟨R,hr,missC,len⟩ := miss c hc
  have ne := SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) hr
  have hit : meets A R := fun V hv => meets_of_mem law hr ne V (inc hv)
  obtain ⟨x,xr,count⟩ : ∃ x∈R, 1<(A.filter fun S => x∈S).card := by
    by_contra! h
    have cap := by_rows hit h
    rw [Nat.mul_one] at cap
    exact many.not_ge (cap.trans len)
  obtain ⟨U,hu,V,hv,diff⟩ := Finset.one_lt_card.mp count
  obtain ⟨u,xu⟩ := Finset.mem_filter.mp hu
  obtain ⟨v,xv⟩ := Finset.mem_filter.mp hv
  have common : c∈U∩V := Finset.mem_inter.mpr ⟨root U u,root V v⟩
  have left : 1≤(U∩V∩R).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨xu,xv⟩,xr⟩⟩
  have mid : (U∩V∩R).card<(U∩V).card := Finset.card_lt_card
    ⟨Finset.inter_subset_left,fun h => missC (Finset.mem_inter.mp (h common)).2⟩
  have r := (Finset.mem_filter.mp u).2
  have q := (Finset.mem_filter.mp v).2
  have right := (proper law (sub u) (sub v) diff).trans_le (Nat.le_of_lt_succ r)
  have cov := shared_at (lowRate lo hi (by omega : b≤9)) (by omega : s-(U∩V).card≤b)
    law (inc u) (inc v) ⟨c,root U u⟩ ⟨c,root V v⟩ (by omega) (by omega) (by omega)
  have bound := splitCover lo hi law bad miss top cov hr len le_rfl (right.le.trans sb)
  have cap := universal (by omega : 2*b≤N-41) sb left mid right
  rw [Nat.sub_add_cancel (by omega : 41≤N)] at cap
  unfold ceiling
  omega

def mixedLength (n : ℕ) := if 392≤n then 8 else if 331≤n then 7 else 6

private def wage (n l : ℕ) := if l=7 then 5*n/3 else if l=8 then 5*n/6 else 2*n/3

private def mixedCost (n b : ℕ) :=
  if b=6 then plain n b (b-1)+DegreeBudget n b else
  max (plain n b (b-1)+b) (ceiling n b (b-1)+DegreeBudget n b)

private def screen (n b : ℕ) : Prop :=
  let l := max 7 b
  let w := wage n l
  cleared n 26 1 l w (plain n b (b-3)+DegreeBudget n b) ∧
  cleared n 26 (b-3) l w (mixedCost n b) ∧
  cleared n 26 (b-1) l w (ceiling n b b+(if b=6 then DegreeBudget n b else 0)) ∧
  cleared n 26 (b-1) (b+1) (wage n (b+1)) (plain n b b+b)

private instance (n b : ℕ) : Decidable (screen n b) := by unfold screen; dsimp only; infer_instance

private theorem checked (lo : 310≤N) (hi : N≤399) : screen N (mixedLength N) := by
  have tab : (List.range' 310 90).all (fun n => decide (screen n (mixedLength n)))=true := by
    iterate 8 (apply chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩))

/-- The omission length controls the defect rows. A longer, crooked
witness is used only in the one-mark count. -/
theorem mixed (lo : 310≤N) (hi : N≤399) (law : Legal (Ground N) F) (bad : B N<F.card) :
    ∃ x∈Ground N, ∀ S∈F, S.card≤mixedLength N → x∈S := by
  by_contra! fail
  let b := mixedLength N
  let l := max 7 b
  have range : 6≤b ∧ b≤8 ∧ b≤reach N := by
    unfold b mixedLength reach
    split_ifs <;> omega
  have miss : Miss F N b := by
    intro x hx
    obtain ⟨V,v,len,out⟩ := fail x hx
    exact ⟨V,v,out,len⟩
  obtain ⟨x,hx,root⟩ := sharedPrefix lo hi law bad
  have fixed {s : ℕ} (sb : s≤b) (V) (hv : V∈before F (s+1)) : x∈V :=
    root V (Finset.mem_filter.mp hv).1
      ((Nat.le_of_lt_succ (Finset.mem_filter.mp hv).2).trans (sb.trans range.2.2))
  obtain ⟨V,hv,out,v⟩ := miss x hx
  have count : (before F l).card≤DegreeBudget N b := by
    apply (Finset.card_le_card _).trans
      ((MixedOmitter20258.actual_degree law hv out).trans (degreeBudget_mono N v))
    intro S hs
    obtain ⟨mem,len⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨mem,root S mem (by unfold l at len; omega)⟩
  obtain ⟨m,c,T,cut,lt⟩ := shortCut (by omega) hi law bad miss range.2.1
  have low : m≤26 := by unfold stopAt at lt; split at lt <;> omega
  have non (S) (hs : S∈F) :=
    SmallKernel112.actual_member_nonempty_of_two law (by unfold B at bad; omega) hs
  obtain ⟨P,hp,least⟩ := Finset.exists_min_image F Finset.card ⟨V,hv⟩
  have small := (least V hv).trans v
  have two : 2≤P.card := by
    obtain ⟨U,_,len,_,h⟩ := GradeWeight.minimum law bad cut
    exact len.trans (h P hp)
  have basic := fun {s} (ps : P.card≤s) (sb : s≤b) =>
    ordinary (by omega) hi law bad miss range.2.1 hp (non P hp) ps sb
  have dense := fun {s} (sb : s≤b) =>
    commonCost (by omega) hi law bad miss range.2.1 sb hx (fixed sb)
  have force {k j w u : ℕ} (pos : 1≤k) (len : k<P.card) (big : 7≤j)
      (ok : cleared N 26 k j w u) : u<mass F+(before F j).card :=
    pressure (by omega) law bad cut (fun S hs => len.trans_le (least S hs)) pos big (reduce low ok)
  have ok : screen N b := checked lo hi
  obtain ⟨early,mid,full,last⟩ := ok
  by_cases short : P.card≤b-3
  · exact (force le_rfl two (le_max_left ..) early).not_ge
      (Nat.add_le_add (basic short (Nat.sub_le ..)) count)
  by_cases under : P.card≤b-1
  · have need : mixedCost N b<mass F+(before F l).card :=
      force (by omega) (by omega) (le_max_left ..) mid
    apply need.not_ge
    unfold mixedCost
    split
    · exact Nat.add_le_add (basic under (Nat.sub_le ..)) count
    next h =>
      have e : b-1+1=l := by unfold l; omega
      rcases le_or_gt (before F l).card b with few|many
      · exact (Nat.add_le_add (basic under (Nat.sub_le ..)) few).trans (le_max_left ..)
      exact (Nat.add_le_add (dense (Nat.sub_le b 1) (e.symm ▸ many)) count).trans (le_max_right ..)
  rcases le_or_gt (before F (b+1)).card b with few|many
  · exact (force (by omega) (by omega) (by omega) last).not_ge
      (Nat.add_le_add (basic small le_rfl) few)
  have need := force (by omega) (by omega) (le_max_left ..) full
  apply need.not_ge
  apply Nat.add_le_add (dense le_rfl many)
  split
  · exact count
  next h =>
    suffices before F l=∅ by rw [this,Finset.card_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨mem,sz⟩ := Finset.mem_filter.mp hs
    have := least S (Finset.mem_filter.mp mem).1
    unfold l at sz
    omega

end JSP233.GradeFresh
