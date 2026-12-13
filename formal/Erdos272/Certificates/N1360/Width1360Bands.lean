module

public import Erdos272.Certificates.N1360.Width1360Price

@[expose] public section
namespace JSP233.Width1360Window
open FusionWindow (short local_bound splitCells)
open SpikeWindow (safe valid marked slope rate pay_bound)
open PrimitiveWindow (pay)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258 Density41
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

def cost (rs ts : List Row) (n l r j k x : ℕ) :=
  marked rs n l + marked ts n j + (k*(r-1)+1)*(rate rs n r + rate ts n r) + r*n*x

def floorCut (a r : ℕ) := max 1 ((443*a/5000-17)/(r-1))

private theorem floor_bound {a r : ℕ} (ha : 200≤a) {s : ℕ} (hs : 2≤s) (small : s≤floorCut a r) :
    5000*((r-1)*s+17)≤443*a := by
  unfold floorCut at small
  have d := Nat.mul_le_mul_left (r-1) (show s≤(443*a/5000-17)/(r-1) by omega)
  have upper := Nat.mul_div_le (443*a/5000-17) (r-1)
  omega

private theorem offset {r d n p x y : ℕ} (dr : d≤r) (save : r*n*y≤(r-1)*p) :
    ((r-d)*(r-1)+1)*p+r*n*(x+d*y) ≤ (r*(r-1)+1)*p+r*n*x := by
  have claim := Nat.mul_le_mul_left d save
  have eq : (r*(r-1)+1)*p=((r-d)*(r-1)+1)*p+d*((r-1)*p) := by
    conv => lhs; arg 1; arg 1; arg 1; rw [←Nat.sub_add_cancel dr]
    ring
  nlinarith only [eq,claim]

/-- A short progression can itself serve as the first transversal. When
there is no such member, all off-list progressions incur the longer cutoff. -/
theorem chargeRows {l r a b h x y j I K : ℕ} (rs ts : List Row) (bs : List ℕ)
    (height : 1000≤h) (low : 11≤j ∧ j≤l) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : RowWindow.cells (rs++ts) l h 2 bs=true) (localTest : short rs ts j l h x y=true)
    (high : b≤1700) (save : r*b*y≤(r-1)*(rate rs b r + rate ts b r))
    (left : 200≤a)
    (shortCost : fits a b (floorCut a r) h (min (h-(b+1)/2) (slope rs l + slope ts j)) (cost rs ts b l r j I h))
    (middle : fits a b I h (min (h-(b+1)/2) (slope rs l + slope ts j)) (cost rs ts b l r j K h))
    (bound : fits a b K h (min (h-(b+1)/2) (slope rs l + slope ts j)) (cost rs ts b l r j r x)) :
    FiniteCuts19227.Band l r a b := by
  classical
  intro m ml mr N F c T lo hi legal cut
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
  let p := min (h-(b+1)/2) (slope rs l + slope ts j)
  have hp : p+(b+1)/2≤h := by unfold p; omega
  have charge {s X : ℕ} {V : Finset ℤ} (hv : V∈F) (big : 2≤V.card) (size : V.card≤s)
      (good : ∀ S∈CrookedMembers F, S.card<l → x+(l-S.card)*y≤X ∨ h≤X)
      (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) :
      h*A.card+p*(StepAP F 1).card ≤ (∑ S∈A,(Pool S).card)+marked rs b l+marked ts b j+
        (s*(r-1)+1)*(rate rs b r + rate ts b r)+r*b*X := by
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have safeRows := ok
    simp only [List.all_append,Bool.and_eq_true] at safeRows
    have credit := pay_bound (A:=C) (by omega) legal cut hi lowL mr (by omega)
      ((Finset.filter_subset _ _).trans inside) hv big size
      (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.1
    have extra := pay_bound (A:=C) (by omega) legal cut hi low.1 mr (by omega)
      ((Finset.filter_subset _ _).trans inside) hv big size
      (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.2
    let E := A.filter fun S => S.card<l
    have count : E.card≤r*b := by
      apply le_trans _ (Nat.mul_le_mul mr hi)
      apply le_trans _ (cut.root_bound legal (by omega))
      apply Finset.card_le_card
      intro S hs
      obtain ⟨inA,shorter⟩ := Finset.mem_filter.mp hs
      obtain ⟨inF,bad⟩ := Finset.mem_filter.mp (sub inA)
      have sparse := cut.sparse
      have hit : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨inF,bad,by omega⟩
      exact Finset.mem_filter.mpr ⟨hit,by by_contra miss; have := cut.minimum S hit miss; omega⟩
    have due := Nat.mul_le_mul_right X count
    have each (S) (hs : S∈A) : h≤(Pool S).card+(if S.card≤225 then pay rs l (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S) else 0)
        +(if S.card<l then X else 0) := by
      have bad := (Finset.mem_filter.mp (sub hs)).2
      split
      · next top =>
        have price := local_bound (valid ok) low.2 (by omega) (two S (sub hs)) top bad checks localTest
        by_cases shorter : S.card<l
        · rw [ite_eq_left shorter] at price ⊢
          rcases good S (sub hs) shorter with bound|bound <;> omega
        · simpa only [ite_eq_right shorter] using price
      · next large => exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
          bad (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum
    rw [Finset.sum_add_distrib] at sum
    dsimp only [C] at credit extra
    rw [Nat.mul_add (s*(r-1)+1)]
    dsimp only [E] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(b+1)/2) (slope rs l + slope ts j))
    rw [Nat.add_mul] at hc
    dsimp only [p]
    omega
  by_cases tiny : ∃ V∈F, 2≤V.card ∧ V.card≤I
  · obtain ⟨V,hv,big,smallV⟩ := tiny
    apply upper lo hi (by omega) legal shortCost long0 hp
    intro A sub
    have price := charge (X:=h) hv big smallV (fun _ _ _ => Or.inr le_rfl) A sub
    unfold cost
    dsimp only [p] at price ⊢
    omega
  have longer {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : I<S.card :=
    lt_of_not_ge (fun smallS => tiny ⟨S,hs,big,smallS⟩)
  by_cases existsSmall : ∃ V∈F, 2≤V.card ∧ V.card≤K
  · obtain ⟨V,hv,big,smallV⟩ := existsSmall
    apply upper lo hi (by omega) legal middle longer hp
    intro A sub
    have price := charge (X:=h) hv big smallV (fun _ _ _ => Or.inr le_rfl) A sub
    unfold cost
    dsimp only [p] at price ⊢
    omega
  have long {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : K<S.card :=
    lt_of_not_ge (fun smallS => existsSmall ⟨S,hs,big,smallS⟩)
  apply upper lo hi (by omega) legal bound long hp
  intro A sub
  obtain ⟨V,hV,least⟩ := Finset.exists_min_image (CrookedMembers F) Finset.card ⟨T,ct⟩
  let d := l-V.card
  have size : V.card≤r-d := by have := least T ct; rw [cut.size] at this; dsimp [d]; omega
  have price := charge (X:=x+d*y) (Finset.mem_filter.mp hV).1 (two V hV) size
    (fun S hs _ => Or.inl (Nat.add_le_add_left (Nat.mul_le_mul_right y (Nat.sub_le_sub_left (least S hs) l)) x)) A sub
  have cheaper := offset (x:=x) (show d≤r by unfold d; omega) save
  unfold cost
  dsimp only [p] at price ⊢
  omega

def tests (rs ts : List Row) (j l r I K h x y b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=b+1)
  | a, n::ns =>
    let p := min (h-(n+1)/2) (slope rs l + slope ts j)
    decide (n≤1700 ∧ r*n*y≤(r-1)*(rate rs n r + rate ts n r) ∧ 200≤a ∧
      fits a n (floorCut a r) h p (cost rs ts n l r j I h) ∧
      fits a n I h p (cost rs ts n l r j K h) ∧
      fits a n K h p (cost rs ts n l r j r x)) && tests rs ts j l r I K h x y b (n+1) ns

theorem splitFees {rs ts : List Row} {j l r I K h x y a b : ℕ} (d : ℕ) (ns ms : List ℕ)
    (left : tests rs ts j l r I K h x y d a ns=true)
    (right : tests rs ts j l r I K h x y b (d+1) ms=true) :
    tests rs ts j l r I K h x y b a (ns++ms)=true := by
  induction ns generalizing a with
  | nil =>
    have eq : a=d+1 := of_decide_eq_true left
    rw [eq,List.nil_append]
    exact right
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true] at left
    simp only [List.cons_append,tests,Bool.and_eq_true]
    exact ⟨left.1,ih left.2⟩

theorem bands {l r a b h : ℕ} (rs ts : List Row) (bs : List ℕ) (j I K x y : ℕ) (ns : List ℕ)
    (height : 1000≤h) (low : 11≤j ∧ j≤l) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : RowWindow.cells (rs++ts) l h 2 bs=true) (localTest : short rs ts j l h x y=true)
    (fees : tests rs ts j l r I K h x y b a ns=true) : FiniteCuts19227.Band l r a b := by
  induction ns generalizing a with
  | nil =>
    have empty : a=b+1 := of_decide_eq_true fees
    intro m ml mr N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro m ml mr
    exact join_ground (chargeRows rs ts bs height low tall ok checks localTest fees.1.1 fees.1.2.1 fees.1.2.2.1 fees.1.2.2.2.1 fees.1.2.2.2.2.1 fees.1.2.2.2.2.2 m ml mr)
      (ih fees.2 m ml mr)

#print axioms bands
end JSP233.Width1360Window
