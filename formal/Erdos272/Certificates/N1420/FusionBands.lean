module

public import Erdos272.Certificates.N1500.MinimumUpper
public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.FusionWindow
open PairedWindow (gain point)
open MinimumWindow (Checks upper)
open SpikeWindow (safe valid marked slope rate pay_bound)
open PrimitiveWindow (pay same)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258 Density41
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The two groups have distinct minimum core lengths. For members of
size at least l the two groups use the same ordinary point estimate. -/
def short (rs ts : List Row) (j l h x y : ℕ) : Bool :=
  (List.range l).all fun i =>
    let d := i+1
    decide (h≤x+d*y) || (List.range (l-d)).all fun t =>
      let e := l-d-t
      decide (t<2 ∨ h≤max (e*RowSieve.unit t) (SourceWindow.tailFloor (l-d) t)+(pay rs l t e+pay ts j t e)+(x+d*y))

theorem local_bound {rs ts : List Row} {j l h x y : ℕ} {bs : List ℕ} {S : Finset ℤ}
    (ok : (rs++ts).all Row.valid=true) (jl : j≤l) (base : 2≤l) (two : 2≤S.card)
    (top : S.card≤225) (bad : ¬IsAP S)
    (checks : RowWindow.cells (rs++ts) l h 2 bs=true) (low : short rs ts j l h x y=true) :
    h ≤ (Pool S).card + (pay rs l (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S)) +
      (if S.card<l then x+(l-S.card)*y else 0) := by
  have le := maxAPSize_le_card S
  have start := two_le_maxAPSize two
  split
  swap
  · next big =>
    have eq : l≤MaxAPSize S+Defect S := by unfold Defect; omega
    rw [same eq,same (jl.trans eq),Nat.add_zero]
    have join : ∀ t e, RowWindow.pay rs t e+RowWindow.pay ts t e = RowWindow.pay (rs++ts) t e := by
      intro t e; simp [RowWindow.pay]
    rw [join]
    exact point ok base (by omega) top bad start checks
  next small =>
    have pos := MixedCore200000.crooked_defect_positive two bad
    have proper : MaxAPSize S<S.card := by unfold Defect at pos; omega
    have cut := List.all_eq_true.mp low (l-S.card-1) (List.mem_range.mpr (by omega))
    simp only [show l-S.card-1+1=l-S.card by omega,show l-(l-S.card)=S.card by omega] at cut
    rcases Bool.or_eq_true_iff.mp cut with done|remaining
    · exact (of_decide_eq_true done).trans (Nat.le_add_left ..)
    have hit := of_decide_eq_true (List.all_eq_true.mp remaining _ (List.mem_range.mpr proper))
    have paid := hit.resolve_left (not_lt.mpr start)
    have core := RowSieve.intrinsic two top (le_refl (MaxAPSize S)) (le_refl (Defect S))
    have extra := SourceWindow.tail_le (by omega) (le_refl S.card) top (le_refl (MaxAPSize S))
    exact paid.trans (Nat.add_le_add (Nat.add_le_add (max_le core extra) le_rfl) le_rfl)

def cost (rs ts : List Row) (h n l r j k x : ℕ) :=
  marked rs n l + marked ts n j + (k*(r-1)+1)*(rate rs n r + rate ts n r) + r*n*x -
    gain h (min (h-(n+1)/2) (slope rs l + slope ts j))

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
    (shortCost : PairedWindow.Checks (block a b l r 0 0 h) 0 ((r-1)*r+1) (cost rs ts h b l r j I h))
    (middle : Checks ⟨a,b,l,r,I,h⟩ ((r-1)*r+1) (cost rs ts h b l r j K h))
    (bound : Checks ⟨a,b,l,r,K,h⟩ ((r-1)*r+1) (cost rs ts h b l r j r x)) :
    FiniteCuts19227.Band l r a b := by
  classical
  intro m ml mr
  have lowL := low.1.trans low.2
  have small : b<2^16 := bound.2.2.1
  have left : 161≤a := bound.1
  apply complete (by omega) (by omega)
  intro N F c T lo hi legal cut many _
  have hh : (block a b l r 0 0 h).price=h := by simp [block]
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
  have hp : p+(N+1)/2≤h := by unfold p; omega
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
        · rw [if_pos shorter] at price ⊢
          rcases good S (sub hs) shorter with bound|bound <;> omega
        · simpa only [if_neg shorter] using price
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
    apply PairedWindow.upper lo hi ml mr legal cut shortCost many (p:=p) (by rw [hh]; exact hp)
    intro A sub
    rw [hh]
    have price := charge (X:=h) hv big smallV (fun _ _ _ => Or.inr le_rfl) A sub
    unfold cost
    dsimp only [p] at price ⊢
    omega
  have longer {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : I<S.card :=
    lt_of_not_ge (fun smallS => tiny ⟨S,hs,big,smallS⟩)
  by_cases existsSmall : ∃ V∈F, 2≤V.card ∧ V.card≤K
  · obtain ⟨V,hv,big,smallV⟩ := existsSmall
    apply upper lo hi legal middle longer hp
    intro A sub
    have price := charge (X:=h) hv big smallV (fun _ _ _ => Or.inr le_rfl) A sub
    unfold cost
    dsimp only [p] at price ⊢
    omega
  have long {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : K<S.card :=
    lt_of_not_ge (fun smallS => existsSmall ⟨S,hs,big,smallS⟩)
  apply upper lo hi legal bound long hp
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
  | a, n::ns => decide (n≤1700 ∧ r*n*y≤(r-1)*(rate rs n r + rate ts n r) ∧
      PairedWindow.Checks (block a n l r 0 0 h) 0 ((r-1)*r+1) (cost rs ts h n l r j I h) ∧
      Checks ⟨a,n,l,r,I,h⟩ ((r-1)*r+1) (cost rs ts h n l r j K h) ∧
      Checks ⟨a,n,l,r,K,h⟩ ((r-1)*r+1) (cost rs ts h n l r j r x)) && tests rs ts j l r I K h x y b (n+1) ns

/-- Factor the checks at an exact boundary to keep kernel reductions small. -/
def prefixCells (rs : List Row) (l h d : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=d)
  | a, b::bs => RowWindow.interval rs l h a b && prefixCells rs l h d (b+1) bs

theorem splitCells {rs : List Row} {l h a : ℕ} (d : ℕ) (bs cs : List ℕ)
    (left : prefixCells rs l h d a bs=true) (right : RowWindow.cells rs l h d cs=true) :
    RowWindow.cells rs l h a (bs++cs)=true := by
  induction bs generalizing a with
  | nil =>
    have eq : a=d := of_decide_eq_true left
    rw [eq,List.nil_append]
    exact right
  | cons b bs ih =>
    simp only [prefixCells,Bool.and_eq_true] at left
    simp only [List.cons_append,RowWindow.cells,Bool.and_eq_true]
    exact ⟨left.1,ih left.2⟩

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
    exact join_ground (chargeRows rs ts bs height low tall ok checks localTest fees.1.1 fees.1.2.1 fees.1.2.2.1 fees.1.2.2.2.1 fees.1.2.2.2.2 m ml mr)
      (ih fees.2 m ml mr)

#print axioms bands
end JSP233.FusionWindow
