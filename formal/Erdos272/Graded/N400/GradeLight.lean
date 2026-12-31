module

public import Erdos272.Graded.N400.GradeInitial
public import Erdos272.Graded.N400.GradeMapped
public import Erdos272.Graded.N400.GradeUniform
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeFresh
open StarCompletion PrivatePairExistence APClasses88404 FirstSparseCut20258
open GradeWindow GradeMass GradeBlock SourceBridge208 SparseSmall39 AnchorCompletion38
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 32000

variable {N m l w k u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- A defect of two already pays in full. Only the one-mark members
need a second count. Above l that count also pays for intervals. -/
theorem debit (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (two : ∀ S∈F, 2≤S.card) (big : 7≤l) (w : ℕ) :
    100*(2*w*(CrookedMembers F).card)+GradeTwice.charge N (l-2) 1 0 w*(StepAP F 1).card ≤
      100*(w*(mass F+(before F l).card))+GradeTwice.budget N (l-2) m w := by
  let C := CrookedMembers F
  let A := C.filter fun S => l≤S.card ∧ Defect S=1
  have sub : C⊆F := Finset.filter_subset _ _
  have saved := GradeTwice.solo (A:=A) (a:=l-2) law cut
    ((Finset.filter_subset _ _).trans sub) (by omega) (by
      intro S hs
      obtain ⟨sz,d⟩ := (Finset.mem_filter.mp hs).2
      unfold Defect at d
      omega) (fun _ hs => (Finset.mem_filter.mp hs).2.2.le) w
  have pay : 2*C.card ≤ mass F+(before F l).card+(∑ S∈A,Defect S) := by
    have cost (S) (hs : S∈C) : 2≤min 5 (Defect S)+(if S.card<l then 1 else 0)+
        (if l≤S.card ∧ Defect S=1 then Defect S else 0) := by
      have := MixedCore200000.crooked_defect_positive (two S (sub hs)) (Finset.mem_filter.mp hs).2
      split_ifs <;> omega
    have h := Finset.sum_le_sum cost
    have paid : (∑ S∈C,min 5 (Defect S))≤mass F :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
      Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,Nat.mul_one,Nat.mul_comm C.card] at h
    exact h.trans (Nat.add_le_add (Nat.add_le_add paid le_rfl) le_rfl)
  have step := Nat.mul_le_mul_left 100 (Nat.mul_le_mul_left w pay)
  rw [←Nat.mul_assoc w 2,Nat.mul_comm w 2,Nat.mul_add w,Nat.mul_add 100] at step
  unfold C at step
  omega

def rebate (n l w : ℕ) :=
  min (2*w-(n+1)/2) (GradeTwice.charge n (l-2) 1 0 w/100)

def cleared (n m k l w u : ℕ) : Prop :=
  (n+1)/2≤2*w ∧ CenterFill.fits n n k (2*w) (rebate n l w)
    (w*u+(GradeTwice.budget n (l-2) m w+99)/100)
instance (n m k l w u : ℕ) : Decidable (cleared n m k l w u) := by unfold cleared; infer_instance

/-- A single comparison forces a lower bound on the sum of the two
observed quantities. The AP minimum k+1 and the tariff l are independent. -/
theorem pressure (lo : 62≤N) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (least : ∀ S∈F, k<S.card) (pos : 1≤k)
    (big : 7≤l) (fit : cleared N m k l w u) : u<mass F+(before F l).card := by
  by_contra! cap
  apply bad.not_ge
  obtain ⟨wide,cover⟩ := fit
  refine CenterFill.upper le_rfl le_rfl lo law cover (fun hs _ => least _ hs)
    (by unfold rebate; omega) ?_
  intro A sub
  have signed := debit law cut (fun S hs => by have := least S hs; omega) big w
  have save := Nat.mul_le_mul_right (StepAP F 1).card
    (show 100*rebate N l w ≤ GradeTwice.charge N (l-2) 1 0 w by unfold rebate; omega)
  rw [Nat.mul_assoc] at save
  have bound := Nat.mul_le_mul_left (2*w) (Finset.card_le_card sub)
  have top := Nat.mul_le_mul_left w cap
  omega

private theorem lowRate (lo : 62≤N) (hi : N≤399) (sm : m≤9) :
    Price N m (N-41) := by
  refine ⟨by omega,by omega,.inr ⟨by omega,?_⟩⟩
  intro i h
  rw [Nat.sub_add_cancel (by omega : 41≤N),Nat.mul_add]
  omega

def ceiling (n m s : ℕ) :=
  (2*((s-1)*(m-1)+2)*n+636*s-loss (s-3))/2

private theorem crowded {s : ℕ} (lo : 62≤N) (hi : N≤399) (sm : m≤9)
    (pos : 1≤m) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (le : s≤m) (many : (if s<m then m else m*m)<(before F (s+1)).card) :
    mass F≤ceiling N m s := by
  have h := restriction_at (lowRate lo hi sm) (by omega) law cut pos s le many
  rw [Nat.sub_add_cancel (by omega : 41≤N)] at h
  unfold ceiling
  omega

def middleCost (n m : ℕ) := max (PrefixCost.ordinary (n-41) m (m-1)+m)
  (ceiling n m (m-1)+DegreeBudget n m)

/-- Three ranges for the shortest member. At the last length, a sparse
layer lets us move the one-mark threshold up one more step. -/
def pass (n m w v : ℕ) : Prop :=
  cleared n m 1 m w (PrefixCost.ordinary (n-41) m (m-3)+DegreeBudget n m) ∧
  cleared n m (m-3) m w (middleCost n m) ∧
  cleared n m (m-1) m w (ceiling n m m) ∧
  cleared n m (m-1) (m+1) v (PrefixCost.ordinary (n-41) m m+m*m)
instance (n m w v : ℕ) : Decidable (pass n m w v) := by unfold pass; infer_instance

theorem light {v : ℕ} (lo : 62≤N) (hi : N≤399) (big : 7≤m) (sm : m≤9)
    (law : Legal (Ground N) F) (bad : B N<F.card) (cut : Cut N F m c T)
    (ok : pass N m w v) : False := by
  obtain ⟨P,hp,two,small,least⟩ := GradeWeight.minimum law bad cut
  have usual := fun {s} (ps : P.card≤s) (le : s≤m) =>
    (lowRate lo hi sm).simple law cut hp two ps le
  have root : (before F m).card≤DegreeBudget N m :=
    GradeWeight.rooted law cut (Finset.Subset.refl _)
  obtain ⟨low,mid,high,last⟩ := ok
  by_cases short : P.card≤m-3
  · exact (pressure lo law bad cut (fun S hs => by have := least S hs; omega)
      le_rfl big low).not_ge (Nat.add_le_add (usual short (Nat.sub_le ..)) root)
  by_cases under : P.card≤m-1
  · have need := pressure lo law bad cut (fun S hs => by have := least S hs; omega)
      (by omega) big mid
    apply need.not_ge
    rcases le_or_gt (before F m).card m with few|many
    · exact (Nat.add_le_add (usual under (Nat.sub_le ..)) few).trans (le_max_left ..)
    have cap := crowded (s:=m-1) lo hi sm (by omega) law cut (Nat.sub_le ..) (by
      rw [ite_eq_left (show m-1<m by omega),Nat.sub_add_cancel (by omega : 1≤m)]
      exact many)
    exact (Nat.add_le_add cap root).trans (le_max_right ..)
  have full : ∀ S∈F,m-1<S.card := fun S hs => by have := least S hs; omega
  rcases le_or_gt (before F (m+1)).card (m*m) with few|many
  · exact (pressure lo law bad cut full (by omega) (by omega) last).not_ge
      (Nat.add_le_add (usual small le_rfl) few)
  have cap := crowded lo hi sm (by omega) law cut le_rfl (by simpa using many)
  have empty : before F m=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨h,s⟩ := Finset.mem_filter.mp hs
    have := full S (Finset.mem_filter.mp h).1
    omega
  have need := pressure lo law bad cut full (by omega) big high
  rw [empty,Finset.card_empty,Nat.add_zero] at need
  exact need.not_ge cap

def six (n : ℕ) : Prop :=
  cleared n 6 1 7 (5*n/3) (PrefixCost.ordinary (n-41) 6 6+n) ∧
  21*(n-2)≤quota n ∧ CenterFill.fits n n 4 (price n) 0 (price n*(26*(n-2))) ∧
  CenterFill.fits n n 5 (price n) 0 (price n*(28*(n-2)-30))
instance (n : ℕ) : Decidable (six n) := by unfold six; infer_instance

private theorem smallCut (lo : 62≤N) (hi : N≤399)
    (law : Legal (Ground N) F) (bad : B N<F.card) (cut : Cut N F 6 c T)
    (ok : six N) : False := by
  obtain ⟨P,hp,two,small,least⟩ := GradeWeight.minimum law bad cut
  obtain ⟨low,early,mid,full⟩ := ok
  rcases le_or_gt (before F 7).card N with few|many
  · have cap := (lowRate lo hi (by decide : 6≤9)).simple law cut hp two small le_rfl
    exact (pressure lo law bad cut (fun S hs => by have := least S hs; omega)
      le_rfl (by decide) low).not_ge (Nat.add_le_add cap few)
  have stop {k u : ℕ} (len : k<P.card) (ok : CenterFill.fits N N k (price N) 0 (price N*u))
      (bound : (CrookedMembers F).card≤u) : False := by
    apply bad.not_ge
    apply CenterFill.upper le_rfl le_rfl lo law ok (fun hs _ => len.trans_le (least _ hs))
      (by unfold price; split <;> omega)
    intro A sub
    rw [Nat.zero_mul,Nat.add_zero]
    exact (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans bound)).trans (Nat.le_add_left ..)
  have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : 6+1≤N) law hp
    (Finset.card_pos.mp (by omega)) cut.crooked
  have bound {r : ℕ} (size : P.card≤r) : (CrookedMembers F).card≤(5*r+1)*(N-2) :=
    cap.trans (Nat.mul_le_mul_right _ (by change 5*P.card+1≤_; omega))
  by_cases first : P.card≤4
  · exact (total35 (by omega) hi law bad).not_ge
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans ((bound first).trans early))
  by_cases next : P.card≤5
  · exact stop (by omega) mid (bound next)
  apply stop (by omega) full
  obtain ⟨U,hU,V,hV,left,right,_⟩ := GradeRank.pair (r:=6) (by decide) law
    (Finset.filter_subset _ _) (fun _ hs => Nat.le_of_lt_succ (Finset.mem_filter.mp hs).2)
    many (by omega)
  obtain ⟨hU,s⟩ := Finset.mem_filter.mp hU
  obtain ⟨hV,t⟩ := Finset.mem_filter.mp hV
  have hit := Finset.card_pos.mp (show 0<(U∩V).card by omega)
  have count := TwoTransversals20258.actual_two (by omega : 2≤N) (by omega : 6+1≤N) law
    (Finset.mem_filter.mp hU).1 (hit.mono Finset.inter_subset_left)
    (Finset.mem_filter.mp hV).1 (hit.mono Finset.inter_subset_right) cut.crooked
  have u := Finset.card_sdiff_add_card_inter U V
  have v := Finset.card_sdiff_add_card_inter V U
  rw [Finset.inter_comm V U] at v
  have prod := Nat.mul_le_mul_right (N-2) (Nat.mul_le_mul
    (show (U\V).card≤6-(U∩V).card by omega) (show (V\U).card≤6-(U∩V).card by omega))
  apply count.trans
  rw [show Nat.choose 6 2=15 by decide]
  have h : (U∩V).card=2 ∨ (U∩V).card=3 ∨ (U∩V).card=4 := by omega
  rcases h with h|h|h <;> rw [h] at prod ⊢ <;> norm_num at prod ⊢ <;> omega

open GradeRange (chunk)

def reach (n : ℕ) := if 370≤n then 8 else 7

/-- The cut m is allowed to be the first empty intersection of
non-APs. There is no condition on the number of shorter APs. -/
theorem later (lo : 310≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F m c T) : reach N<m := by
  have base : initial N<m := by
    obtain ⟨x,g,common⟩ := common (by omega) hi law bad
    obtain ⟨S,h,out,len⟩ := cut.crooked x g
    exact lt_of_not_ge fun e => out (common S (Finset.mem_filter.mp h).1 (len.trans e))
  unfold initial at base
  unfold reach
  by_contra! small
  by_cases a : m=6
  · subst m
    have tab : (List.range' 310 38).all (fun n => decide (six n))=true := by
      iterate 3 (apply chunk 10; · as_aux_lemma => decide +kernel)
      decide +kernel
    apply smallCut (by omega) hi law bad cut
    exact of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr
      ⟨lo,by split_ifs at base <;> omega⟩))
  by_cases b : m=7
  · subst m
    have tab : (List.range' 310 90).all
        (fun n => decide (pass n 7 (5*n/3) (5*n/6)))=true := by
      iterate 8 (apply chunk 10; · as_aux_lemma => decide +kernel)
      decide +kernel
    exact light (by omega) hi (by decide) (by decide) law bad cut (w:=5*N/3) (v:=5*N/6)
      (of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)))
  have h : m=8 ∧ 370≤N := by split_ifs at base small <;> omega
  obtain ⟨rfl,large⟩ := h
  have tab : (List.range' 370 30).all
      (fun n => decide (pass n 8 (5*n/6) (2*n/3)))=true := by
    iterate 2 (apply chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact light (by omega) hi (by decide) (by decide) law bad cut (w:=5*N/6) (v:=2*N/3)
    (of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨large,by omega⟩)))

open DenseDeletion40 Density41 in
theorem sharedPrefix (lo : 310≤N) (hi : N≤399) (law : Legal (Ground N) F)
    (bad : B N<F.card) : ∃ c∈Ground N, ∀ S∈CrookedMembers F, S.card≤reach N → c∈S := by
  have sparse : 12*reach N≤N := by unfold reach; split <;> omega
  by_cases root : ∃ c∈Ground N, ∀ S∈Retained N 12 F, ¬IsAP S → c∈S
  · obtain ⟨c,hc,h⟩ := root
    refine ⟨c,hc,?_⟩
    intro S hs sz
    obtain ⟨mem,non⟩ := Finset.mem_filter.mp hs
    exact h S (Finset.mem_sdiff.mpr ⟨mem,fun d =>
      (not_lt_of_ge ((Nat.mul_le_mul_left 12 sz).trans sparse)) (Finset.mem_filter.mp d).2.2⟩) non
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) law bad root
  have bound := later lo hi law bad cut
  refine ⟨c,cut.ground,?_⟩
  intro S hs sz
  by_contra miss
  obtain ⟨mem,non⟩ := Finset.mem_filter.mp hs
  have h := cut.minimum S (actual_sparse_membership.mpr
    ⟨mem,non,(Nat.mul_le_mul_left 12 sz).trans sparse⟩) miss
  omega

end JSP233.GradeFresh
