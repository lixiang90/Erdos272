module

public import Erdos272.Certificates.N1360.Width1360Price
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.CrowdedWindow
open Width1360Window (fits upper)
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- From 60 onward, each large crooked member pays its full price in triples.
The remaining ones share the first root and cost at most mN. -/
private theorem tail {m a b : ℕ} {q : Bool} (size : if q then m≤10 else 60≤m) (enough : 1050≤a) (small : b≤1094)
    (valid : fits a b (if q then 8 else 1) 875 0 ((if q then 91 else b/12)*b*875)) : Win m a b := by
  intro N F c T lo hi legal cut
  by_contra! counter
  apply not_le_of_gt counter
  apply upper lo hi (by omega) legal valid _ (by omega)
  swap
  · intro S hs two
    split
    · next eq =>
      rw [ite_eq_left eq] at size
      by_contra! short
      have small := Nat.mul_le_mul (show m-1≤9 by omega) short
      exact not_le_of_gt counter (FortyFourFamily20258.of_member (by omega) (by omega) legal hs cut.crooked (by omega))
    · exact two
  intro A sub
  cases q
  swap
  · simp only [ite_true] at size ⊢
    have hit := (actual_sparse_membership.mp cut.omitter).1
    have sz := cut.size
    by_cases ne : T.Nonempty
    swap
    · have one : F⊆{T} := by
        intro R hr
        apply Finset.mem_singleton.mpr
        by_contra diff
        exact ne ((isAP_nonempty (legal.2 R hr T hit diff)).mono Finset.inter_subset_right)
      have lim := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans (Finset.card_le_card one)
      rw [Finset.card_singleton] at lim
      have lower : 1≤91*b := Nat.mul_pos (by omega) (by omega)
      omega
    have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
      legal hit ne cut.crooked
    have enough : (m-1)*T.card≤90 := by
      rw [sz]; exact Nat.mul_le_mul (by omega : m-1≤9) size
    have high : (m-1)*T.card+1≤91 := by omega
    have lim := (Finset.card_le_card sub).trans (cap.trans (Nat.mul_le_mul high (by omega : N-2≤b)))
    omega
  simp only [Bool.false_eq_true,ite_false] at size ⊢
  let E := A.filter fun S => S.card<m
  have lim := cut.sparse
  have count : E.card≤b/12*b := by
    apply le_trans _ (Nat.mul_le_mul (show m≤b/12 by omega) hi)
    apply le_trans _ (cut.root_bound legal (by omega))
    apply Finset.card_le_card
    intro S hs
    obtain ⟨ha,short⟩ := Finset.mem_filter.mp hs
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub ha)
    have hit : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨mem,bad,by omega⟩
    exact Finset.mem_filter.mpr ⟨hit,by by_contra miss; have := cut.minimum S hit miss; omega⟩
  have individual (S) (hs : S∈A) :
      875≤(Pool S).card+(if S.card<m then 875 else 0) := by
    split
    · omega
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem)
      bad (by decide : 4≤60) (by decide) (by omega) (by decide +kernel : 875≤UniformNumeric84364.value 60)).trans (by omega)
  have paid := Finset.sum_le_sum individual
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at paid
  dsimp only [E] at count
  omega

def pass (q : Bool) : ℕ → List ℕ → Bool
  | a, [] => decide (a=1095)
  | a, b::bs => decide (1050≤a ∧ b≤1094 ∧ fits a b (if q then 8 else 1) 875 0 ((if q then 91 else b/12)*b*875)) && pass q (b+1) bs

private theorem checked {m a : ℕ} (q : Bool) (size : if q then m≤10 else 60≤m) (bs : List ℕ) (ok : pass q a bs=true) : Win m a 1094 := by
  induction bs generalizing a with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    intro N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (tail (q:=q) size ok.1.1 ok.1.2.1 ok.1.2.2) (ih ok.2)

theorem ends {m : ℕ} (size : m≤10 ∨ 60≤m) : Win m 1050 1094 :=
  by
    rcases size with sm|big
    · exact checked true sm [1054,1059,1065,1071,1078,1085,1093,1094] (by decide +kernel)
    exact checked false big [1051,1053,1055,1056,1057,1058,1060,1062,1064,1066,1067,1068,
      1070,1072,1074,1076,1078,1080,1081,1082,1084,1086,1088,1090,1091,1092,1093,1094] (by decide +kernel)

#print axioms ends
end JSP233.CrowdedWindow
