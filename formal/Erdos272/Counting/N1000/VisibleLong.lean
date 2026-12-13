module

public import Erdos272.Certificates.N1360.Width1360Price
public import Erdos272.Counting.N19227.FiniteCuts19227
public import Erdos272.Counting.N20258.MixedOmitter20258

@[expose] public section
namespace JSP233.VisibleWindow
open Width1360Window (fits upper)
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

open AnchorCompletion38 SparseSmall39

def limit (b : ℕ) := max (82*(b-2)) (80*b*b/1000)

/-- A short transversal saves a full row. Otherwise all nontrivial
progressions have at least ten terms. -/
private theorem tail {m a b : ℕ} (size : m≤10 ∨ 60≤m) (enough : 1000≤a) (small : b≤1049)
    (regular : fits a b 1 835 0 (limit b*835))
    (long : fits a b 9 835 0 (91*(b-2)*835)) : Win m a b := by
  intro N F c T lo hi legal cut
  have nb := cut.sparse
  rcases size with size|size
  · have upperSmall (k r : ℕ) (paid : fits a b k 835 0 (r*835))
        (length : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card)
        (count : (CrookedMembers F).card≤r) : F.card≤B N := by
      apply upper lo hi (by omega) legal paid length (by omega)
      intro A sub
      have := (Finset.card_le_card sub).trans count
      omega
    by_cases short : ∃ S∈F,2≤S.card ∧ S.card≤9
    · obtain ⟨S,hs,low,high⟩ := short
      have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
        legal hs (Finset.card_pos.mp (by omega)) cut.crooked
      have fee := Nat.mul_le_mul (show m-1≤9 by omega) high
      exact upperSmall _ _ regular (fun _ two => two) (cap.trans
        ((Nat.mul_le_mul (by omega : (m-1)*S.card+1≤82) (by omega : N-2≤b-2)).trans (le_max_left ..)))
    have hit := (actual_sparse_membership.mp cut.omitter).1
    have sz := cut.size
    by_cases ne : T.Nonempty
    swap
    · refine upperSmall _ _ long (fun {S} hs two => lt_of_not_ge (fun s => short ⟨S,hs,two,s⟩)) ?_
      have one : F⊆{T} := by
        intro R hr
        apply Finset.mem_singleton.mpr
        by_contra diff
        exact ne ((isAP_nonempty (legal.2 R hr T hit diff)).mono Finset.inter_subset_right)
      have count := Finset.card_le_card ((show CrookedMembers F⊆F from Finset.filter_subset _ _).trans one)
      rw [Finset.card_singleton] at count
      omega
    have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
      legal hit ne cut.crooked
    have fee := Nat.mul_le_mul (show m-1≤9 by omega) (show T.card≤10 by omega)
    refine upperSmall _ _ long (fun {S} hs two => ?_) (cap.trans
      (Nat.mul_le_mul (by omega : (m-1)*T.card+1≤91) (by omega : N-2≤b-2)))
    exact lt_of_not_ge (fun s => short ⟨S,hs,two,s⟩)
  apply upper lo hi (by omega) legal regular (fun _ two => two) (by omega)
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
      835≤(Pool S).card+(if S.card<m then 835 else 0) := by
    split
    · omega
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem)
      bad (by decide : 4≤60) (by decide) (by omega) (by decide +kernel : 835≤UniformNumeric84364.value 60)).trans (by omega)
  have paid := Finset.sum_le_sum individual
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at paid
  dsimp only [E] at count
  omega

def pass : ℕ → List ℕ → Bool
  | a, [] => decide (a=1050)
  | a, b::bs => decide (1000≤a ∧ b≤1049 ∧ fits a b 1 835 0 (limit b*835) ∧
      fits a b 9 835 0 (91*(b-2)*835)) && pass (b+1) bs

private theorem checked {m a : ℕ} (size : m≤10 ∨ 60≤m) (bs : List ℕ) (ok : pass a bs=true) : Win m a 1049 := by
  induction bs generalizing a with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    intro N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (tail size ok.1.1 ok.1.2.1 ok.1.2.2.1 ok.1.2.2.2) (ih ok.2)

theorem ends {m : ℕ} (size : m≤10 ∨ 60≤m) : Win m 1000 1049 :=
  checked size [1000,1001,1002,1003,1005,1007,1009,1011,1013,1015,1018,1021,1024,1027,1031,1035,
    1039,1044,1048,1049] (by decide +kernel)

#print axioms ends
end JSP233.VisibleWindow
