module

public import Erdos272.Certificates.N1500.MinimumUpper
public import Erdos272.Certificates.N1600.SpikeBands

@[expose] public section
namespace JSP233.MinimumWindow
open PairedWindow (gain local_bound)
open SpikeWindow (safe valid marked slope rate pay_bound fee)
open PrimitiveWindow (short pay)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258 Density41
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open scoped Classical BigOperators
set_option autoImplicit false

def shortFee (rs : List Row) (h n l r K : ℕ) :=
  marked rs n l+(K*(r-1)+1)*rate rs n r+r*n*h-gain h (min (h-(n+1)/2) (slope rs l))

private theorem offset {r d n p x y : ℕ} (dr : d≤r) (save : r*n*y≤(r-1)*p) :
    ((r-d)*(r-1)+1)*p+r*n*(x+d*y) ≤ (r*(r-1)+1)*p+r*n*x := by
  have claim := Nat.mul_le_mul_left d save
  have eq : (r*(r-1)+1)*p=((r-d)*(r-1)+1)*p+d*((r-1)*p) := by
    conv => lhs; arg 1; arg 1; arg 1; rw [←Nat.sub_add_cancel dr]
    ring
  nlinarith only [eq,claim]

/-- A short progression can itself serve as the first transversal. When
there is no such member, all off-list progressions incur the longer cutoff. -/
theorem chargeRows {l r a b h x y K : ℕ} (rs : List Row) (bs : List ℕ)
    (height : 1000≤h) (low : 11≤l) (tall : h≤UniformNumeric84364.value 226) (ok : rs.all safe=true)
    (checks : RowWindow.cells rs l h 2 bs=true) (localTest : short rs l h x y=true)
    (high : b≤1700) (save : r*b*y≤(r-1)*rate rs b r)
    (shortCost : PairedWindow.Checks (block a b l r 0 0 h) 0 ((r-1)*r+1) (shortFee rs h b l r K))
    (bound : Checks ⟨a,b,l,r,K,h⟩ ((r-1)*r+1) (fee rs h b l r x)) :
    FiniteCuts19227.Band l r a b := by
  classical
  intro m ml mr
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
  let p := min (h-(b+1)/2) (slope rs l)
  have hp : p+(N+1)/2≤h := by unfold p; omega
  have charge {s X : ℕ} {V : Finset ℤ} (hv : V∈F) (big : 2≤V.card) (size : V.card≤s)
      (good : ∀ S∈CrookedMembers F, S.card<l → x+(l-S.card)*y≤X ∨ h≤X)
      (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) :
      h*A.card+p*(StepAP F 1).card ≤ (∑ S∈A,(Pool S).card)+marked rs b l+
        (s*(r-1)+1)*rate rs b r+r*b*X := by
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have credit := pay_bound (A:=C) (by omega) legal cut hi low mr (by omega)
      ((Finset.filter_subset _ _).trans inside) hv big size
      (fun S hs => (Finset.mem_filter.mp hs).2) ok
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
    have each (S) (hs : S∈A) : h≤(Pool S).card+(if S.card≤225 then pay rs l (MaxAPSize S) (Defect S) else 0)
        +(if S.card<l then X else 0) := by
      have bad := (Finset.mem_filter.mp (sub hs)).2
      split
      · next top =>
        have price := local_bound (valid ok) (by omega) (two S (sub hs)) top bad checks localTest
        by_cases shorter : S.card<l
        · rw [if_pos shorter] at price ⊢
          rcases good S (sub hs) shorter with bound|bound <;> omega
        · simpa only [if_neg shorter] using price
      · next large => exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
          bad (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum
    dsimp only [C] at credit
    dsimp only [E] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(b+1)/2) (slope rs l))
    dsimp only [p]
    omega
  by_cases existsSmall : ∃ V∈F, 2≤V.card ∧ V.card≤K
  · obtain ⟨V,hv,big,smallV⟩ := existsSmall
    apply PairedWindow.upper lo hi ml mr legal cut shortCost many (p:=p) (by rw [hh]; exact hp)
    intro A sub
    rw [hh]
    have price := charge (X:=h) hv big smallV (fun _ _ _ => Or.inr le_rfl) A sub
    unfold shortFee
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
  unfold fee
  dsimp only [p] at price ⊢
  omega

def tests (rs : List Row) (l r K h x y b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b<a)
  | a, n::ns => decide (n≤1700 ∧ r*n*y≤(r-1)*rate rs n r ∧
      PairedWindow.Checks (block a n l r 0 0 h) 0 ((r-1)*r+1) (shortFee rs h n l r K) ∧
      Checks ⟨a,n,l,r,K,h⟩ ((r-1)*r+1) (fee rs h n l r x)) && tests rs l r K h x y b (n+1) ns

theorem bands {l r a b h : ℕ} (rs : List Row) (bs : List ℕ) (K x y : ℕ) (ns : List ℕ)
    (height : 1000≤h) (low : 11≤l) (tall : h≤UniformNumeric84364.value 226) (ok : rs.all safe=true)
    (checks : RowWindow.cells rs l h 2 bs=true) (localTest : short rs l h x y=true)
    (fees : tests rs l r K h x y b a ns=true) : FiniteCuts19227.Band l r a b := by
  induction ns generalizing a with
  | nil =>
    have empty : b<a := of_decide_eq_true fees
    intro m ml mr N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro m ml mr
    exact join_ground (chargeRows rs bs height low tall ok checks localTest fees.1.1 fees.1.2.1 fees.1.2.2.1 fees.1.2.2.2 m ml mr)
      (ih fees.2 m ml mr)

#print axioms bands
end JSP233.MinimumWindow
