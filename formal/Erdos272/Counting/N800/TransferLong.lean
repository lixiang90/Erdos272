module

public import Erdos272.Certificates.N1360.Width1360Price
public import Erdos272.Counting.N19227.FiniteCuts19227
public import Erdos272.Counting.N20258.MixedOmitter20258

@[expose] public section
namespace JSP233.TransferWindow
open Width1360Window (fits upper)
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

open AnchorCompletion38 SparseSmall39

def limit (b : ℕ) := max (65*(b-2)) (80*b*b/1000)

/-- A first obstruction with at most nine points gives two short
transversals. From 49 on, the triple pool controls the long members. -/
private theorem tail {m a b : ℕ} (size : m≤9 ∨ 49≤m) (enough : 800≤a) (small : b≤849)
    (regular : fits a b 1 666 0 (limit b*666) ∧ fits a b 8 666 0 (73*(b-2)*666)) : Win m a b := by
  intro N F c T lo hi legal cut
  have nb := cut.sparse
  rcases size with size|size
  · by_cases little : ∃ S∈F,2≤S.card ∧ S.card≤8
    · obtain ⟨S,hit,two,eight⟩ := little
      have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
        legal hit (Finset.card_pos.mp (by omega)) cut.crooked
      have fee := Nat.mul_le_mul (show m-1≤8 by omega) eight
      apply upper lo hi (by omega) legal regular.1 (fun _ two => two) (by omega)
      intro A sub
      have count : A.card≤limit b := (Finset.card_le_card sub).trans (cap.trans
        ((Nat.mul_le_mul (by omega : (m-1)*S.card+1≤65) (by omega : N-2≤b-2)).trans (le_max_left ..)))
      omega
    have large {S} (hs : S∈F) (two : 2≤S.card) : 8<S.card :=
      lt_of_not_ge fun h => little ⟨S,hs,two,h⟩
    apply upper lo hi (by omega) legal regular.2 large (by omega)
    intro A sub
    have hit := (actual_sparse_membership.mp cut.omitter).1
    have sz := cut.size
    have count : A.card≤73*(b-2) := by
      by_cases ne : T.Nonempty
      · have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
          legal hit ne cut.crooked
        have fee := Nat.mul_le_mul (show m-1≤8 by omega) (show T.card≤9 by omega)
        exact (Finset.card_le_card sub).trans (cap.trans
          (Nat.mul_le_mul (by omega : (m-1)*T.card+1≤73) (by omega : N-2≤b-2)))
      have one : F⊆{T} := by
        intro R hr
        apply Finset.mem_singleton.mpr
        by_contra diff
        exact ne ((isAP_nonempty (legal.2 R hr T hit diff)).mono Finset.inter_subset_right)
      have bound := Finset.card_le_card (sub.trans
        ((show CrookedMembers F⊆F from Finset.filter_subset _ _).trans one))
      rw [Finset.card_singleton] at bound
      omega
    omega
  apply upper lo hi (by omega) legal regular.1 (fun _ two => two) (by omega)
  intro A sub
  let E := A.filter fun S => S.card<m
  have count : E.card≤limit b := by
    have cap := MixedOmitter20258.actual_quadratic (by omega : 2≤N) legal
      (actual_sparse_membership.mp cut.omitter).1 cut.misses (by have := cut.size; omega)
    rw [cut.size] at cap
    have inc : E⊆RootPart (CrookedMembers F) c := by
      intro S hs
      obtain ⟨ha,short⟩ := Finset.mem_filter.mp hs
      obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub ha)
      have hit : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨mem,bad,by omega⟩
      exact Finset.mem_filter.mpr ⟨sub ha,by by_contra miss; have := cut.minimum S hit miss; omega⟩
    have lt : (E.card:ℝ)≤ShortTransversal20258.rootPrice N m :=
      (Nat.cast_le.mpr (Finset.card_le_card inc)).trans cap
    have high : (N:ℝ)≤b := by exact_mod_cast hi
    have pos : 0≤(m:ℝ) := by positivity
    have h : (12:ℝ)*m≤N := by exact_mod_cast (show 12*m≤N by omega)
    apply le_trans _ (le_max_right ..)
    apply (Nat.le_div_iff_mul_le (by decide : 0<1000)).mpr
    unfold ShortTransversal20258.rootPrice at lt
    exact_mod_cast (show (E.card:ℝ)*1000≤80*b*b by
      nlinarith only [lt,pos,mul_le_mul_of_nonneg_left high pos,
        mul_nonneg (show 0≤(b:ℝ)-12*m by linarith only [high,h])
          (show 0≤(b:ℝ)+12*m by positivity),sq_nonneg ((b:ℝ)-12*m),sq_nonneg (b:ℝ)])
  have individual (S) (hs : S∈A) :
      666≤(Pool S).card+(if S.card<m then 666 else 0) := by
    split
    · omega
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem)
      bad (by decide : 4≤49) (by decide) (by omega) (by decide +kernel : 666≤UniformNumeric84364.value 49)).trans (by omega)
  have paid := Finset.sum_le_sum individual
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at paid
  dsimp only [E] at count
  omega

def pass : ℕ → List ℕ → Bool
  | a, [] => decide (a=850)
  | a, b::bs => decide (800≤a ∧ b≤849 ∧ fits a b 1 666 0 (limit b*666) ∧
    fits a b 8 666 0 (73*(b-2)*666)) && pass (b+1) bs

private theorem checked {m a : ℕ} (size : m≤9 ∨ 49≤m) (bs : List ℕ) (ok : pass a bs=true) : Win m a 849 := by
  induction bs generalizing a with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    intro N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (tail size ok.1.1 ok.1.2.1 ok.1.2.2) (ih ok.2)

theorem ends {m : ℕ} (size : m≤9 ∨ 49≤m) : Win m 800 849 :=
  checked size [800,801,802,803,804,805,806,807,808,810,812,814,816,818,820,822,825,828,831,834,837,840,842,845,848,849] (by decide +kernel)

open SpikeWindow (safe valid marked slope rate pay_bound)
open APClasses88404 SourceBridge208 FirstSparseCut20258
open PrimitiveWindow (pay)
open RowWindow (Row)

/-- For the longer cuts all short members can be paid in full.  Only
the actual upper end of the ground interval constrains the height. -/
def rateTest (rs : List Row) (l r h a b : ℕ) : Prop :=
  62≤a ∧ b≤1700 ∧ (b+1)/2≤h ∧ fits a b 1 h (min (h-(b+1)/2) (slope rs l))
    (marked rs b l+(r*(r-1)+1)*rate rs b r+r*b*h)

instance (rs : List Row) (l r h a b : ℕ) : Decidable (rateTest rs l r h a b) := by
  unfold rateTest
  infer_instance

def rateTests (rs : List Row) (l r h b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=b+1)
  | a, n::ns => decide (rateTest rs l r h a n) && rateTests rs l r h b (n+1) ns

theorem flatBands {l r a b h : ℕ} (rs : List Row) (bs ns : List ℕ)
    (low : 19≤l) (tall : h≤UniformNumeric84364.value 226) (ok : rs.all safe=true)
    (checks : RowWindow.cells rs l h 2 bs=true)
    (localTest : PrimitiveWindow.short rs l h h 0=true)
    (fees : rateTests rs l r h b a ns=true) : FiniteCuts19227.Band l r a b := by
  classical
  induction ns generalizing a with
  | nil =>
    have empty : a=b+1 := of_decide_eq_true fees
    intro m ml mr N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [rateTests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro m ml mr N F c T lo hi legal cut
    by_cases small : N≤n
    swap
    · exact ih fees.2 m ml mr (by omega) hi legal cut
    obtain ⟨base,limit,height,fit⟩ := fees.1
    apply upper lo small base legal fit (fun _ two => two) (by omega)
    intro A sub
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have credit := pay_bound (A:=C) (by omega) legal cut small (by omega : 11≤l) mr (by omega)
      ((Finset.filter_subset _ _).trans inside) (actual_sparse_membership.mp cut.omitter).1
      (by rw [cut.size]; omega) (cut.size.le.trans mr) (fun S hs => (Finset.mem_filter.mp hs).2) ok
    let E := A.filter fun S => S.card<l
    have count : E.card≤r*n := by
      apply le_trans _ (Nat.mul_le_mul mr small)
      apply le_trans _ (cut.root_bound legal (by omega))
      apply Finset.card_le_card
      intro S hs
      obtain ⟨inA,shorter⟩ := Finset.mem_filter.mp hs
      obtain ⟨inF,bad⟩ := Finset.mem_filter.mp (sub inA)
      have sparse := cut.sparse
      have hit : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨inF,bad,by omega⟩
      exact Finset.mem_filter.mpr ⟨hit,by by_contra miss; have := cut.minimum S hit miss; omega⟩
    have each (S) (hs : S∈A) : h≤(Pool S).card+(if S.card≤225 then pay rs l (MaxAPSize S) (Defect S) else 0)
        +(if S.card<l then h else 0) := by
      have bad := (Finset.mem_filter.mp (sub hs)).2
      by_cases less : S.card<l
      · rw [ite_eq_left less]; omega
      rw [ite_eq_right less,Nat.add_zero]
      split
      · next top =>
        have price := PrimitiveWindow.local_bound (valid ok) low (by omega) top bad checks localTest
        simpa only [ite_eq_right less,Nat.add_zero] using price
      · exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
          bad (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum
    have due := Nat.mul_le_mul_right h count
    dsimp only [C] at credit
    dsimp only [E] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(n+1)/2) (slope rs l))
    omega

#print axioms flatBands
#print axioms ends
end JSP233.TransferWindow
