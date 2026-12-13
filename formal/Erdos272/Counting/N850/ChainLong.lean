module

public import Erdos272.Certificates.N1360.Width1360Price
public import Erdos272.Counting.N19227.FiniteCuts19227
public import Erdos272.Counting.N20258.MixedOmitter20258

@[expose] public section
namespace JSP233.ChainWindow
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
private theorem tail {m a b : ℕ} (size : m≤9 ∨ 49≤m) (enough : 850≤a) (small : b≤899)
    (regular : fits a b 1 700 0 (limit b*700) ∧ fits a b 8 700 0 (73*(b-2)*700)) : Win m a b := by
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
      700≤(Pool S).card+(if S.card<m then 700 else 0) := by
    split
    · omega
    obtain ⟨mem,bad⟩ := Finset.mem_filter.mp (sub hs)
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S mem)
      bad (by decide : 4≤49) (by decide) (by omega) (by decide +kernel : 700≤UniformNumeric84364.value 49)).trans (by omega)
  have paid := Finset.sum_le_sum individual
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at paid
  dsimp only [E] at count
  omega

def pass : ℕ → List ℕ → Bool
  | a, [] => decide (a=900)
  | a, b::bs => decide (850≤a ∧ b≤899 ∧ fits a b 1 700 0 (limit b*700) ∧
    fits a b 8 700 0 (73*(b-2)*700)) && pass (b+1) bs

private theorem checked {m a : ℕ} (size : m≤9 ∨ 49≤m) (bs : List ℕ) (ok : pass a bs=true) : Win m a 899 := by
  induction bs generalizing a with
  | nil =>
    simp only [pass,decide_eq_true_eq] at ok
    intro N F c T lo hi
    omega
  | cons n ns ih =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (tail size ok.1.1 ok.1.2.1 ok.1.2.2) (ih ok.2)

theorem ends {m : ℕ} (size : m≤9 ∨ 49≤m) : Win m 850 899 :=
  checked size [852,855,858,861,864,867,870,873,876,879,882,885,888,891,894,897,899] (by decide +kernel)

#print axioms ends
end JSP233.ChainWindow
