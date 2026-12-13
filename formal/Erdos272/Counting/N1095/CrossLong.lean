module

public import Erdos272.Certificates.N1360.Width1360Price
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.CrossWindow
open Width1360Window (fits upper)
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- From 60 onward, each large crooked member pays its full price in triples.
The remaining ones share the first root and cost at most mN. -/
private theorem tail {m a b : ℕ} (size : m≤10 ∨ 60≤m) (enough : 1095≤a) (small : b≤1119)
    (valid : fits a b 1 914 0 (b/12*b*914)) : Win m a b := by
  intro N F c T lo hi legal cut
  apply upper lo hi (by omega) legal valid (fun _ h => h) (by omega)
  intro A sub
  rcases size with sm|size
  · have hit := (actual_sparse_membership.mp cut.omitter).1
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
      have lower : 1≤b/12*b := Nat.mul_pos (by omega) (by omega)
      omega
    have cap := TwoTransversals20258.actual_member (by omega : 2≤N) (by omega : m+1≤N)
      legal hit ne cut.crooked
    have enough : (m-1)*T.card≤90 := by
      rw [sz]; exact Nat.mul_le_mul (by omega : m-1≤9) sm
    have high : (m-1)*T.card+1≤b/12 := by omega
    have lim := (Finset.card_le_card sub).trans (cap.trans (Nat.mul_le_mul high (by omega : N-2≤b)))
    omega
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
      914≤(Pool S).card+(if S.card<m then 914 else 0) := by
    split
    · omega
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem)
      bad (by decide : 4≤60) (by decide) (by omega) (by decide +kernel : 914≤UniformNumeric84364.value 60)).trans (by omega)
  have paid := Finset.sum_le_sum individual
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at paid
  dsimp only [E] at count
  omega

def pass : ℕ → List ℕ → Bool
  | a, [] => decide (a=1120)
  | a, b::bs => decide (1095≤a ∧ b≤1119 ∧ fits a b 1 914 0 (b/12*b*914)) && pass (b+1) bs

private theorem checked {m a : ℕ} (size : m≤10 ∨ 60≤m) (bs : List ℕ) (ok : pass a bs=true) : Win m a 1119 := by
  induction bs generalizing a with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    intro N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (tail size ok.1.1 ok.1.2.1 ok.1.2.2) (ih ok.2)

theorem ends {m : ℕ} (size : m≤10 ∨ 60≤m) : Win m 1095 1119 :=
  checked size [1096,1098,1100,1102,1104,1106,1108,1110,1112,1115,1116,1118,1119] (by decide +kernel)

#print axioms ends
end JSP233.CrossWindow
