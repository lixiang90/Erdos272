module

public import Erdos272.Counting.N800.TransferLong
public import Erdos272.Counting.N19227.FiniteCuts19227
public import Erdos272.Counting.N20258.MixedOmitter20258

@[expose] public section
namespace JSP233.GradeWindow
open Width1360Window (fits upper)
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

open AnchorCompletion38 SparseSmall39

/-- The largest short size needed in the first-cut argument.
Only the listed grounds lose a unit relative to N / 12. -/
def cutoff (n : ℕ) : ℕ :=
  n / 12 - if n ≤ 403 ∨ (408 ≤ n ∧ n ≤ 413) ∨ (420 ≤ n ∧ n ≤ 425) ∨
    (432 ≤ n ∧ n ≤ 436) ∨ (444 ≤ n ∧ n ≤ 446) ∨ n = 457 ∨ n = 469 ∨ n = 481 then 1 else 0

def firstSize (n : ℕ) := if 692 ≤ n then 8 else if 534 ≤ n then 7 else 6
def lastSize (n : ℕ) := min (cutoff n+1) (36+(n-400)/30)

private def height (n : ℕ) := min (83*n/100) (UniformNumeric84364.value (lastSize n))
private def lowHeight (n : ℕ) := if n=401 then 332 else height n
private def cap (n : ℕ) := ((firstSize n-1)*firstSize n+1)*(n-2)

private def Valid (n : ℕ) : Prop :=
  (n+1)/2 ≤ lowHeight n ∧ fits n n 1 (lowHeight n) 0 (cap n * lowHeight n) ∧
  (n+1)/2 ≤ height n ∧ fits n n 1 (height n) 0 (DegreeBudget n (cutoff n)*height n)

private instance (n : ℕ) : Decidable (Valid n) := by unfold Valid; infer_instance

private def check (a length : ℕ) : Bool :=
  (List.range' a length).all fun n => decide (Valid n)

private theorem block {n a length : ℕ} (lo : a≤n) (hi : n<a+length)
    (ok : check a length = true) : Valid n := by
  unfold check at ok
  apply of_decide_eq_true
  exact List.all_eq_true.mp ok n (List.mem_range'_1.mpr ⟨lo,hi⟩)

private theorem valid {N : ℕ} (lo : 400≤N) (hi : N≤698) : Valid N := by
  by_cases h0 : N<420
  · exact block (a:=400) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h1 : N<440
  · exact block (a:=420) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h2 : N<460
  · exact block (a:=440) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h3 : N<480
  · exact block (a:=460) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h4 : N<500
  · exact block (a:=480) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h5 : N<520
  · exact block (a:=500) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h6 : N<540
  · exact block (a:=520) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h7 : N<560
  · exact block (a:=540) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h8 : N<580
  · exact block (a:=560) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h9 : N<600
  · exact block (a:=580) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h10 : N<620
  · exact block (a:=600) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h11 : N<640
  · exact block (a:=620) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h12 : N<660
  · exact block (a:=640) (length:=20) (by omega) (by omega) (by decide +kernel)
  by_cases h13 : N<680
  · exact block (a:=660) (length:=20) (by omega) (by omega) (by decide +kernel)
  exact block (a:=680) (length:=19) (by omega) (by omega) (by decide +kernel)

open FirstSparseCut20258

/-- If all crooked members below lastSize contain c, then every member
missing c must have more than cutoff N points in any counterexample. -/
theorem short_omitter {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (root : ∀ S∈CrookedMembers F, S.card<lastSize N → c∈S)
    (mem : T∈F) (miss : c∉T) (short : T.card≤cutoff N) : F.card≤B N := by
  obtain ⟨_,_,hp,ok⟩ := valid lo hi
  apply upper le_rfl le_rfl (by omega : 62≤N) law ok (fun _ two => two) (by omega)
  intro A sub
  have fee (S) (hs : S∈A) :
      height N≤(Pool S).card+(if c∈S then height N else 0) := by
    split
    · omega
    next out =>
      have size : lastSize N ≤ S.card := le_of_not_gt (fun h => out (root S (sub hs) h))
      obtain ⟨inF,bad⟩ := Finset.mem_filter.mp (sub hs)
      rw [Nat.add_zero]
      apply UniformCardPool20258.pool_floor (s:=lastSize N) (by omega : N≤2^18) (law.1 S inF) bad
        (by unfold lastSize cutoff; split <;> omega) (by unfold lastSize; omega) size
      exact min_le_right ..
  have due := Finset.sum_le_sum fee
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at due
  have bound : (A.filter fun S => c∈S).card ≤ DegreeBudget N (cutoff N) := by
    apply (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans
    apply (MixedOmitter20258.actual_degree law mem miss).trans
    exact Finset.sum_le_sum_of_subset (Finset.range_mono short)
  rw [Nat.mul_comm (height N),Nat.zero_mul,Nat.add_zero]
  exact due.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)

/-- Both ends of the first empty-intersection argument, uniformly in N. -/
theorem cut_ends {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (cut : Cut N F m c T) (short : m ≤ cutoff N)
    (size : m≤firstSize N ∨ lastSize N≤m) : F.card≤B N := by
  have nb := cut.sparse
  have hit := (actual_sparse_membership.mp cut.omitter).1
  have sz := cut.size
  rcases size with small|large
  · obtain ⟨hp,ok,_⟩ := valid lo hi
    apply upper le_rfl le_rfl (by omega : 62≤N) law ok (fun _ two => two) (by omega)
    intro A sub
    have count : A.card≤cap N := by
      by_cases ne : T.Nonempty
      · have bound := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
          law hit ne cut.crooked
        exact (Finset.card_le_card sub).trans (bound.trans (Nat.mul_le_mul_right _
          (Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right small 1) (sz.le.trans small)) 1)))
      have one : F⊆{T} := by
        intro R hr
        apply Finset.mem_singleton.mpr
        by_contra diff
        exact ne ((isAP_nonempty (law.2 R hr T hit diff)).mono Finset.inter_subset_right)
      have bound := Finset.card_le_card (sub.trans
        ((show CrookedMembers F⊆F from Finset.filter_subset _ _).trans one))
      rw [Finset.card_singleton] at bound
      unfold cap
      exact bound.trans ((show 1≤1*(N-2) by omega).trans (Nat.mul_le_mul_right _ (by omega)))
    have cost := Nat.mul_le_mul_right (lowHeight N) count
    rw [Nat.mul_comm (lowHeight N)]
    omega
  apply short_omitter lo hi law _ hit cut.misses (sz.le.trans short)
  intro S hs sm
  by_contra miss
  obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hs
  have sp : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨mem,bad,by omega⟩
  exact (not_le.mpr sm) (large.trans (cut.minimum S sp miss))

theorem ends {m : ℕ} (size : m≤8 ∨ 49≤m) : Win m 697 698 := by
  intro N F c T lo hi law cut
  have h := cut.sparse
  exact cut_ends (by omega) hi law cut (by unfold cutoff; split <;> omega)
    (by unfold lastSize firstSize; split_ifs <;> omega)

end JSP233.GradeWindow
