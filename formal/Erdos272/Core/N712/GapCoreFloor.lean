module

public import Erdos272.Core.N712.GapCoreRate
public import Erdos272.Core.N736.TwoMarksFloor

@[expose] public section
namespace JSP233.GapCore
open StarCompletion PrivatePairExistence SourceBridge208 IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

def price (a e : ℕ) := e*unit a+extra a e
def value (t e : ℕ) :=
  if 11≤t ∧ t≤21 ∧ e≤threshold t then
    max (TwoMarksFloor.value t e) (price t e)
  else TwoMarksFloor.value t e

private theorem tests : ∀ t∈Finset.Icc 11 21,∀ e∈Finset.Icc 0 (threshold t),
    price t e ≤ (threshold t+1)*RowSieve.unit t ∧
    price t e ≤ e*RowSieve.unit 22 ∧
    ∀ a∈Finset.Icc t 21, price t e ≤ price a e := by
  decide +kernel

private theorem rising (a : ℕ) {i j : ℕ} (le : i≤j) : price a i≤price a j := by
  apply Nat.add_le_add (Nat.mul_le_mul_right _ le)
  unfold extra
  split
  · exact Nat.mul_le_mul_right 2 (Nat.choose_le_choose 2 le)
  exact le_rfl

theorem intrinsic {N t e : ℕ} {S : Finset ℤ} (hi : N≤2^18) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (two : 2≤S.card) (top : S.card≤225)
    (core : t≤MaxAPSize S) (few : e≤Defect S) : value t e≤(Pool S).card := by
  have old := TwoMarksFloor.intrinsic hi inside bad two top core few
  unfold value
  split
  swap
  · exact old
  rename_i ok
  obtain ⟨lo,lim,k⟩ := ok
  refine max_le old ?_
  obtain ⟨many,big,mono⟩ := tests _ (Finset.mem_Icc.mpr ⟨lo,lim⟩) e
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _,k⟩)
  by_cases wide : 22≤MaxAPSize S
  · exact big.trans (RowSieve.intrinsic two top wide few)
  by_cases more : threshold t<Defect S
  · exact many.trans (RowSieve.intrinsic two top core more)
  have small : Defect S≤threshold (MaxAPSize S) := by
    unfold threshold at more ⊢
    split_ifs at more ⊢ <;> omega
  exact (mono _ (Finset.mem_Icc.mpr ⟨core,by omega⟩)).trans
    ((rising _ few).trans (source two (lo.trans core) (by omega) small))

example : value 13 4=212 := by decide +kernel
example : value 16 3=231 := by decide +kernel
#print axioms intrinsic
end JSP233.GapCore
