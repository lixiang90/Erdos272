module

public import Erdos272.Graded.N400.GradeChargeAP

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open FirstSparseCut20258 GradeMass
open CenterFill
open Width1360Window (lower)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {n k h m d : ℕ} {F G : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def slot (n k m h d : ℕ) : ℕ × ℕ :=
  let w := (n-1)/d
  let a := slope m (w+2)
  let r := rate n h d
  (r*a, r*((w+2)^2+a-4*tail w k))

def basis (n m : ℕ) := 4*m*(allowance n)

/-- The loss is measured relative to the length bound already
used for this family. The defect on the left belongs to the full family. -/
private theorem localCut (hi : n≤720) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (low : 7≤m) (hd : 0<d) (sub : G⊆F) (k h : ℕ) :
    (slot n k m h d).1*mass F≤basis n m*saved G n k h d+
      m*(allowance n)*(slot n k m h d).2 := by
  let w := (n-1)/d
  let r := rate n h d
  let a := slope m (w+2)
  let A := (StepAP F d).card
  let t := tail w k
  let g := t-(StepAP G d).card
  have inc : (StepAP G d).card≤A := Finset.card_le_card (Finset.filter_subset_filter _ sub)
  have top : t≤A+g := by unfold g; omega
  have cap : 4*m*(allowance n)*A+a*mass F≤m*(allowance n)*((w+2)^2+a) := deficit hi law cut low hd
  have fee : (w+2)^2+a≤((w+2)^2+a-4*t)+4*t := by omega
  have joint : a*mass F≤4*m*(allowance n)*g+m*(allowance n)*((w+2)^2+a-4*t) := by
    linarith only [cap,Nat.mul_le_mul_left (4*m*(allowance n)) top,Nat.mul_le_mul_left (m*(allowance n)) fee]
  change r*a*mass F≤4*m*(allowance n)*(r*g)+m*(allowance n)*(r*((w+2)^2+a-4*t))
  linarith only [Nat.mul_le_mul_left r joint]

/-- A short prefix of the strides, evaluated with ordinary integer arithmetic. -/
def tally (n k m h : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let a := tally n k m h i
    let b := slot n k m h (i+2)
    (a.1+b.1,a.2+b.2)

def credit (n k m h u : ℕ) := (tally n k m h u).1 / basis n m
def expense (n k m h u : ℕ) := (tally n k m h u).2 / 4

theorem rebate (hi : n≤720) (law : Legal (Ground n) F)
    (cut : Cut n F m c T) (low : 7≤m) (sub : G⊆F) (k h u : ℕ) (len : u+2≤n) :
    credit n k m h u*mass F ≤ (∑ d∈Finset.Icc 1 (n-1),saved G n k h d)+expense n k m h u := by
  have pay (i : ℕ) : (tally n k m h i).1*mass F≤
      basis n m*(∑ d∈Finset.Icc 2 (i+1), saved G n k h d)+m*(allowance n)*(tally n k m h i).2 := by
    induction i with
    | zero => simp [tally]
    | succ i ih =>
      have now := localCut hi law cut low (by omega : 0 < i+2) sub k h
      rw [tally,Finset.sum_Icc_succ_top (by omega : 2 ≤ i+1+1),show i+1+1=i+2 from rfl]
      dsimp only
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add (m*(allowance n))]
      omega
  have inc := Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by decide : 1≤2)
    (by omega : u+1≤n-1)) (f:=saved G n k h)
  have c : credit n k m h u*basis n m≤(tally n k m h u).1 := Nat.div_mul_le_self _ _
  have fee : (tally n k m h u).2<4*(expense n k m h u+1) := by unfold expense; omega
  have pos : 0<m*(allowance n) := Nat.mul_pos (by omega) (by unfold allowance; split <;> omega)
  apply Nat.le_of_lt_succ
  have bound := pay u
  refine Nat.lt_of_mul_lt_mul_left (show basis n m*_ < basis n m*_ from ?_)
  unfold basis at c bound ⊢
  linarith only [bound,Nat.mul_le_mul_right (mass F) c,
    Nat.mul_le_mul_left (4*m*(allowance n)) inc,Nat.mul_lt_mul_of_pos_left fee pos]

end JSP233.GradeBlank
