module

public import Erdos272.Certificates.N1160.TwinCharge
public import Erdos272.Certificates.N1310.Dual1310Flex

@[expose] public section
namespace JSP233.TwinWindow
open Width1360Window (fits upper floorCut)
open FusionWindow (short local_bound splitCells)
open SpikeWindow (slope)
open Dual1310Window (threshold linear_price square_price surcharge)
open PrimitiveWindow (pay)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258 Density41
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open DescentWindow (Caps ordinary flexible)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem floor_bound {a r : ℕ} (ha : 200≤a) {s : ℕ} (hs : 2≤s) (small : s≤floorCut a r) :
    5000*((r-1)*s+17)≤443*a := by
  unfold floorCut at small
  have d := Nat.mul_le_mul_left (r-1) (show s≤(443*a/5000-17)/(r-1) by omega)
  have upper := Nat.mul_div_le (443*a/5000-17) (r-1)
  omega

def Costs (rs ts : List Row) (a b r j J I K h x y : ℕ) : Prop :=
  let P := rate rs b K + rate ts b K
  let p := min (h-(b+1)/2) (slope rs r + slope ts j)
  let f := marked rs b r + marked ts b j + b*h
  let W := (r-1)*b
  b≤1263 ∧ 200≤a ∧ I*P≤W*y ∧ W*y≤(r+K-1)*P ∧
  fits a b (floorCut a r) h p (f+(J*(r-1)+1)*P+W*h) ∧
  fits a b J h p (f+max ((r+(K-1)*(K-1))*P+W*h) ((r+I*K)*P+W*(x+(r-1-K)*y))) ∧
  fits a b I h p (f+(r+(r-1)*(r-1))*P+W*x)

instance (rs ts : List Row) (a b r j J I K h x y : ℕ) :
    Decidable (Costs rs ts a b r j J I K h x y) := by unfold Costs; infer_instance

/-- Only two endpoint prices are needed once the second cutoff exceeds K. -/
theorem chargeRows {r a b h x y j J I K : ℕ} (rs ts : List Row) (bs : List ℕ)
    (height : 1000≤h) (low : 11≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : RowWindow.cells (rs++ts) r h 2 bs=true) (localTest : short rs ts j r h x y=true)
    (bounds : 2≤K ∧ K<r) (fees : Costs rs ts a b r j J I K h x y) :
    FiniteCuts19227.Band r r a b := by
  classical
  intro m ml mr N F c T lo hi legal cut
  have eq : m=r := by omega
  subst m
  obtain ⟨high,left,save,extraSave,shortCost,middle,bound⟩ := fees
  have lowL := low.1.trans low.2
  by_contra! counter
  apply not_le_of_gt counter
  have long0 {S : Finset ℤ} (hs : S∈F) (two : 2≤S.card) : floorCut a r<S.card := by
    by_contra! small
    have enough := floor_bound left two small
    have prod := Nat.mul_le_mul_right S.card (Nat.sub_le_sub_right mr 1)
    have := cut.sparse
    exact not_le_of_gt counter (FortyFourFamily20258.of_member (by omega) (by omega) legal hs cut.crooked (by omega))
  obtain ⟨mem,badT,_⟩ := actual_sparse_membership.mp cut.omitter
  have ct : T∈CrookedMembers F := Finset.mem_filter.mpr ⟨mem,badT⟩
  have two (S) (hs : S∈CrookedMembers F) : 2≤S.card := by
    have n : S.Nonempty := by
      by_cases eq : S=T
      · subst S; exact Finset.card_pos.mp (by rw [cut.size]; omega)
      exact (isAP_nonempty (legal.2 S (Finset.mem_filter.mp hs).1 T mem eq)).mono Finset.inter_subset_left
    by_contra small
    have pos := Finset.card_pos.mpr n
    obtain ⟨p,one⟩ := Finset.card_eq_one.mp (show S.card=1 by omega)
    exact (Finset.mem_filter.mp hs).2 (one ▸ singleton_isAP p)
  let p := min (h-(b+1)/2) (slope rs r + slope ts j)
  have hp : p+(b+1)/2≤h := by unfold p; omega
  let P := rate rs b K + rate ts b K
  let f := marked rs b r + marked ts b j + b*h
  let W := (r-1)*b
  have charge {B v X : ℕ} (cap : Caps N F K B)
      (first : (((CrookedMembers F).filter (fun S => S.card<v)).card≤N ∧ X=x+(r-v)*y) ∨ X=h)
      (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) :
      h*A.card+p*(StepAP F 1).card ≤ (∑ S∈A,(Pool S).card)+f+B*P+W*X := by
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have safeRows := ok
    simp only [List.all_append,Bool.and_eq_true] at safeRows
    have credit := charges (A:=C) legal hi lowL ((Finset.filter_subset _ _).trans inside)
      cap (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.1
    have extra := charges (A:=C) legal hi low.1 ((Finset.filter_subset _ _).trans inside)
      cap (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.2
    let E := A.filter fun S => S.card<r
    have count : E.card≤r*b := by
      apply le_trans _ (Nat.mul_le_mul (le_refl r) hi)
      apply le_trans _ (cut.root_bound legal (by omega))
      apply Finset.card_le_card
      intro S hs
      obtain ⟨inA,shorter⟩ := Finset.mem_filter.mp hs
      obtain ⟨inF,bad⟩ := Finset.mem_filter.mp (sub inA)
      have sparse := cut.sparse
      have hit : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨inF,bad,by omega⟩
      exact Finset.mem_filter.mpr ⟨hit,by by_contra miss; have := cut.minimum S hit miss; omega⟩
    have due := surcharge (X:=X) (h:=h) (D:=(A.filter (fun S => S.card<v)).card) (by omega) count (by
      rcases first with ⟨num,_⟩|eq
      · exact .inl ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (num.trans hi))
      exact .inr eq)
    have each (S) (hs : S∈A) : h≤(Pool S).card+(if S.card≤225 then pay rs r (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S) else 0)
        +(if S.card<r then min h X else 0)+(if S.card<v then h-min h X else 0) := by
      have bad := (Finset.mem_filter.mp (sub hs)).2
      split
      · next top =>
        have price := local_bound (valid ok) low.2 (by omega) (two S (sub hs)) top bad checks localTest
        by_cases shorter : S.card<r
        · rw [ite_eq_left shorter] at price ⊢
          by_cases earlier : S.card<v
          · rw [ite_eq_left earlier];omega
          rw [ite_eq_right earlier]
          have le := Nat.mul_le_mul_right y (Nat.sub_le_sub_left (le_of_not_gt earlier) r)
          rcases first with h|h <;> omega
        · rw [ite_eq_right shorter] at price ⊢
          omega
      · next large => exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
          bad (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul] at sum
    rw [Finset.sum_add_distrib] at sum
    dsimp only [C] at credit extra
    dsimp only [f,P,W]
    rw [Nat.mul_add B]
    dsimp only [E] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(b+1)/2) (slope rs r + slope ts j))
    rw [Nat.add_mul] at hc
    dsimp only [p]
    omega
  by_cases tiny : ∃ V∈F, 2≤V.card ∧ V.card≤J
  · obtain ⟨V,hV,big,size⟩ := tiny
    apply upper lo hi (by omega) legal shortCost long0 hp
    intro A sub
    have price := charge (v:=0) (ordinary legal cut (hi.trans high) bounds.1 bounds.2.le hV big size)
      (.inr rfl) A sub
    dsimp only [p,f,P,W] at price ⊢
    omega
  have longer {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : J<S.card :=
    lt_of_not_ge (fun smallS => tiny ⟨S,hs,big,smallS⟩)
  obtain ⟨v,kv,vr,cross,first⟩ := threshold legal cut bounds.2
  have caps := flexible legal cut (hi.trans high) bounds.1 kv vr cross
  have highCost := le_max_left ((r+(K-1)*(K-1))*P+W*h) ((r+I*K)*P+W*(x+(r-1-K)*y))
  have lowCost := le_max_right ((r+(K-1)*(K-1))*P+W*h) ((r+I*K)*P+W*(x+(r-1-K)*y))
  rcases kv.eq_or_lt with eq|lt
  · subst v
    apply upper lo hi (by omega) legal middle longer hp
    intro A sub
    have price := charge (v:=0) caps.1 (.inr rfl) A sub
    dsimp only [p,f,P,W] at price highCost ⊢
    omega
  by_cases small : ∃ V∈F, 2≤V.card ∧ V.card≤I
  · obtain ⟨V,hV,big,size⟩ := small
    apply upper lo hi (by omega) legal middle longer hp
    intro A sub
    have price := charge (caps.2 hV big size) (.inl ⟨first lt,rfl⟩) A sub
    have cheaper := linear_price x lt vr save
    dsimp only [p,f,P,W] at price lowCost ⊢
    omega
  have long {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : I<S.card :=
    lt_of_not_ge (fun smallS => small ⟨S,hs,big,smallS⟩)
  apply upper lo hi (by omega) legal bound long hp
  intro A sub
  have price := charge caps.1 (.inl ⟨first lt,rfl⟩) A sub
  have cheaper := square_price x lt vr extraSave
  dsimp only [p,f,P,W] at price ⊢
  omega

def tests (rs ts : List Row) (j r J I K h x y b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=b+1)
  | a, n::ns =>
    decide (Costs rs ts a n r j J I K h x y) && tests rs ts j r J I K h x y b (n+1) ns

theorem splitDual {rs ts : List Row} {j r J I K h x y a b : ℕ} (d : ℕ) (ns ms : List ℕ)
    (left : tests rs ts j r J I K h x y d a ns=true)
    (right : tests rs ts j r J I K h x y b (d+1) ms=true) :
    tests rs ts j r J I K h x y b a (ns++ms)=true := by
  induction ns generalizing a with
  | nil =>
    have eq : a=d+1 := of_decide_eq_true left
    rw [eq,List.nil_append]
    exact right
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true] at left
    simp only [List.cons_append,tests,Bool.and_eq_true]
    exact ⟨left.1,ih left.2⟩

theorem dualBands {r a b h : ℕ} (rs ts : List Row) (bs : List ℕ) (j J I K x y : ℕ) (ns : List ℕ)
    (height : 1000≤h) (low : 11≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : RowWindow.cells (rs++ts) r h 2 bs=true) (localTest : short rs ts j r h x y=true)
    (bounds : 2≤K ∧ K<r) (fees : tests rs ts j r J I K h x y b a ns=true) : FiniteCuts19227.Band r r a b := by
  induction ns generalizing a with
  | nil =>
    have empty : a=b+1 := of_decide_eq_true fees
    intro m ml mr N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro m ml mr
    exact join_ground (chargeRows rs ts bs height low tall ok checks localTest bounds fees.1 m ml mr)
      (ih fees.2 m ml mr)

#print axioms dualBands
end JSP233.TwinWindow
