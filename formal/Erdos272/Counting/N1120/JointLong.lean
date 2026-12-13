module

public import Erdos272.Certificates.N1360.Width1360Price
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.JointWindow
open Width1360Window (fits upper)
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258
open IntrinsicTriples208
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- From 60 onward, each large crooked member pays its full price in triples.
The remaining ones share the first root and cost at most mN. -/
private theorem tail {m a b : ℕ} (size : 60≤m) (enough : 1000≤a) (small : b≤1159)
    (valid : fits a b 1 945 0 (b/12*b*945)) : Win m a b := by
  intro N F c T lo hi legal cut
  apply upper lo hi (by omega) legal valid (fun _ h => h) (by omega)
  intro A sub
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
      945≤(Pool S).card+(if S.card<m then 945 else 0) := by
    split
    · omega
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem)
      bad (by decide : 4≤60) (by decide) (by omega) (by decide +kernel : 945≤UniformNumeric84364.value 60)).trans (by omega)
  have paid := Finset.sum_le_sum individual
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at paid
  dsimp only [E] at count
  omega

def pass : ℕ → List ℕ → Bool
  | a, [] => decide (a=1160)
  | a, b::bs => decide (1000≤a ∧ b≤1159 ∧ fits a b 1 945 0 (b/12*b*945)) && pass (b+1) bs

private theorem checked {m a : ℕ} (size : 60≤m) (bs : List ℕ) (ok : pass a bs=true) : Win m a 1159 := by
  induction bs generalizing a with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    intro N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (tail size ok.1.1 ok.1.2.1 ok.1.2.2) (ih ok.2)

theorem band60 : FiniteCuts19227.Band 60 96 1120 1159 :=
  fun _ size _ => checked size [1121,1123,1125,1127,1128,1130,1132,1134,1136,1139,1141,1143,1145,1148,1151,1153,1155,1157,1159]
    (by decide +kernel)

#print axioms band60
end JSP233.JointWindow
