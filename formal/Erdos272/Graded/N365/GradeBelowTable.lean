module

public import Erdos272.Graded.N400.GradeLayers
public import Erdos272.Certificates.N699.CenterGrid

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion SparseSmall39 PrivatePairExistence AnchorCompletion38 CenterFill
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

/-- Last size included in the common-point hypothesis. -/
def topSize (n : ℕ) := if n<294 then 24 else if n<310 then 26 else if n<339 then 27 else 30

/-- First size still possible for an arbitrary member missing the root. -/
def lower (n : ℕ) :=
  if n<294 then 19 else if n<310 ∨ n=337 then 24 else if n<339 then 25
  else if n<354 then 31 else if n<387 ∨ n=397 then 32 else 33

def depth (n : ℕ) := if n<339 then 5 else 4

def Paid (n s d u h : ℕ) : Prop :=
  4≤s ∧ s≤549 ∧ (n+1)/2≤h ∧ h≤UniformNumeric84364.value s ∧
    fits n n d h 0 ((h-1)*DegreeBudget n u+h*(u*(∑ i∈Finset.range (d+1), i.choose 2)))

instance (n s d u h : ℕ) : Decidable (Paid n s d u h) := by unfold Paid; infer_instance

def price (n : ℕ) := if n<294 then 174 else if n<310 then 202 else if n<339 then 214 else 276

private def test (n : ℕ) :=
  decide (Paid n (topSize n+1) (depth n) (lower n-1) (price n))

theorem paid {N : ℕ} (lo : 290≤N) (hi : N≤399) :
    Paid N (topSize N+1) (depth N) (lower N-1) (price N) := by
  have ok : (List.range' 290 110).all test=true := by
    iterate 10 (apply GradeRange.chunk 10; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩))

end JSP233.GradeBelow
