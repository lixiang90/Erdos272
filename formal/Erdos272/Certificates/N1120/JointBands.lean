module

public import Erdos272.Certificates.N1120.JointPrice

@[expose] public section
namespace JSP233.JointWindow
open TwinWindow (rate marked safe charges valid)
open Width1360Window (fits upper floorCut)
open SpikeWindow (slope)
open Dual1310Window (threshold surcharge)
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

def Costs (rs ts : List Row) (a b r j K h : ℕ) (ys zs : List ℕ) : Prop :=
  let P := rate rs b K + rate ts b K
  let p := min (h-(b+1)/2) (slope rs r + slope ts j)
  let f := marked rs b r + marked ts b j + b*h
  let W := (r-1)*b
  b≤1263 ∧ 200≤a ∧ steps ys a b r K h p f P W (floorCut a r) zs=true

instance (rs ts : List Row) (a b r j K h : ℕ) (ys zs : List ℕ) :
    Decidable (Costs rs ts a b r j K h ys zs) := by unfold Costs; infer_instance

/-- Use the actual smallest size to choose a transversal. Its bound and
the short-member allowance depend on the same cutoff. -/
theorem chargeRows {r a b h j K : ℕ} {ys zs : List ℕ} (rs ts : List Row) (bs : List ℕ)
    (height : 1000≤h) (low : 11≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : RowWindow.cells (rs++ts) r h 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 2≤K ∧ K<r) (fees : Costs rs ts a b r j K h ys zs) :
    FiniteCuts19227.Band r r a b := by
  classical
  intro m ml mr N F c T lo hi legal cut
  have eq : m=r := by omega
  subst m
  obtain ⟨high,left,feesOK⟩ := fees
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
  let M := F.filter fun S => 2≤S.card
  obtain ⟨V,hV,minimum⟩ := Finset.exists_min_image M Finset.card ⟨T,Finset.mem_filter.mpr ⟨mem,two _ ct⟩⟩
  obtain ⟨hVF,bigV⟩ := Finset.mem_filter.mp hV
  have smallV := (minimum T (Finset.mem_filter.mpr ⟨mem,two _ ct⟩)).trans cut.size.le
  obtain ⟨v,kv,vr,cross,first⟩ := threshold legal cut bounds.2
  obtain ⟨z,t,lowV,upperV,amount⟩ := price kv vr (long0 hVF bigV) smallV feesOK
  have caps : Caps N F K (cap r t v) := by
    have flex := flexible legal cut (hi.trans high) bounds.1 kv vr cross
    unfold cap
    rcases le_total (t*(r-1)+1) (r+min (v-1) t*(v-1)) with lt|lt
    · rw [min_eq_left lt]
      exact ordinary legal cut (hi.trans high) bounds.1 bounds.2.le hVF bigV upperV
    rw [min_eq_right lt]
    rcases le_total (v-1) t with le|le
    · rw [min_eq_left le]; exact flex.1
    · rw [min_eq_right le]; exact flex.2 hVF bigV upperV
  have long {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : z<S.card :=
    lowV.trans_le (minimum S (Finset.mem_filter.mpr ⟨hs,big⟩))
  let X := chargeAt ys r K h v
  have charge (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) :
      h*A.card+p*(StepAP F 1).card ≤ (∑ S∈A,(Pool S).card)+f+cap r t v*P+W*X := by
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have safeRows := ok
    simp only [List.all_append,Bool.and_eq_true] at safeRows
    have credit := charges (A:=C) legal hi lowL ((Finset.filter_subset _ _).trans inside)
      caps (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.1
    have extra := charges (A:=C) legal hi low.1 ((Finset.filter_subset _ _).trans inside)
      caps (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.2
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
      rcases kv.eq_or_lt with eq|lt
      · exact .inr (ite_eq_left eq.ge)
      exact .inl ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans ((first lt).trans hi)))
    have each (S) (hs : S∈A) : h≤(Pool S).card+(if S.card≤225 then pay rs r (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S) else 0)
        +(if S.card<r then min h X else 0)+(if S.card<v then h-min h X else 0) := by
      have bad := (Finset.mem_filter.mp (sub hs)).2
      split
      · next top =>
        by_cases earlier : S.card<v
        · rw [ite_eq_left earlier,ite_eq_left (earlier.trans_le vr)]
          omega
        have localFee := local_bound (le_of_not_gt earlier) (valid ok) low.2 (by omega) (two S (sub hs)) top bad checks localTest
        rw [ite_eq_right earlier]
        dsimp only [X]
        split <;> split_ifs at localFee <;> omega
      · next large => exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
          bad (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul] at sum
    rw [Finset.sum_add_distrib] at sum
    dsimp only [C] at credit extra
    dsimp only [f,P,W]
    rw [Nat.mul_add (cap r t v)]
    dsimp only [E] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(b+1)/2) (slope rs r + slope ts j))
    rw [Nat.add_mul] at hc
    dsimp only [p]
    omega
  apply upper lo hi (by omega) legal amount long hp
  intro A sub
  dsimp only [cost]
  have q := charge A sub
  dsimp only [X,p,f,P,W] at q
  omega

def tests (rs ts : List Row) (j r K h : ℕ) (ys zs : List ℕ) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=b+1)
  | a, n::ns =>
    decide (Costs rs ts a n r j K h ys zs) && tests rs ts j r K h ys zs b (n+1) ns

theorem splitJoint {rs ts : List Row} {j r K h a b : ℕ} {ys zs : List ℕ} (d : ℕ) (ns ms : List ℕ)
    (left : tests rs ts j r K h ys zs d a ns=true)
    (right : tests rs ts j r K h ys zs b (d+1) ms=true) :
    tests rs ts j r K h ys zs b a (ns++ms)=true := by
  induction ns generalizing a with
  | nil =>
    have eq : a=d+1 := of_decide_eq_true left
    rw [eq,List.nil_append]
    exact right
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true] at left
    simp only [List.cons_append,tests,Bool.and_eq_true]
    exact ⟨left.1,ih left.2⟩

theorem jointBands {r a b h : ℕ} (rs ts : List Row) (bs : List ℕ) (j K : ℕ) (ys zs ns : List ℕ)
    (height : 1000≤h) (low : 11≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : RowWindow.cells (rs++ts) r h 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 2≤K ∧ K<r) (fees : tests rs ts j r K h ys zs b a ns=true) : FiniteCuts19227.Band r r a b := by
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

#print axioms jointBands
end JSP233.JointWindow
