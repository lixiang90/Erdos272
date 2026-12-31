module

public import Erdos272.Graded.N339.GradeGapsCell
public import Erdos272.Graded.N400.GradeSaving
import all Erdos272.Graded.N400.GradeSaving

@[expose] public section
namespace JSP233.GradeGaps
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open GradeCharge (multiplier fixed)
open PrefixCharge (safe valid rate Five unit)
open GradeOmit (Counter fitsAll offset scaled bill coeff BandPrice ready Dense floorCount settle fitsAt)
open JointWindow (chargeAt)
open RowWindow (Row)
open PrimitiveWindow (pay earned)
open GradeMass (mass)
open GradeBlank (owed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000

variable {E L N t m h j K : ℕ} {ρ : Rates} {D v u : ℕ} {ys bs : List ℕ} {rs ts : List Row}
  {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def widths (n m j : ℕ) :=
  let levels := if m≤10 then [60,74,84,91,96] else [62,78,84,88,92,96]
  (levels.map (fun a => n*a/100)).filter fun w =>
    decide (3*n≤5*(w+1) ∧ w≤n ∧ 4*GradeTwice.count n (m-2)+2≤w ∧ 4*GradeTwice.count n (j-2)+2≤w)

def bands (n : ℕ) : ℕ → List ℕ → List BandPrice
  | a,[] => [⟨a,(n+1)^2/4,0⟩]
  | a,b::bs => ⟨a,GradeBracket.cutoff n b,0⟩::bands n b bs

private theorem upper (law : Legal (Ground N) F) (lo : 1≤N) :
    (StepAP F 1).card≤(N+1)^2/4 := by
  rcases (StepAP F 1).eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨K,_,M,o,u,_⟩ := GradeBlank.holes law (by decide : 0<1) h
  have b := Nat.pow_le_pow_left (show (N-1)/1+3-K.card≤N+1 by omega) 2
  omega

private theorem chooseBand (n m j i : ℕ) (cap : i≤(n+1)^2/4) :
    ∃ t∈bands n 0 (widths n m j), (t.w≠0 → Dense n t.w i ∧ ready n t.w m ∧ ready n t.w j) ∧
      i≤t.u := by
  have step (bs : List ℕ) (ok : ∀ b∈bs,3*n≤5*(b+1) ∧ b≤n ∧ ready n b m ∧ ready n b j)
      (a : ℕ) (valid : a≠0 → Dense n a i ∧ ready n a m ∧ ready n a j) :
      ∃ t∈bands n a bs,(t.w≠0 → Dense n t.w i ∧ ready n t.w m ∧ ready n t.w j) ∧ i≤t.u := by
    induction bs generalizing a with
    | nil => exact ⟨_,List.mem_cons_self,valid,cap⟩
    | cons b bs ih =>
      by_cases h : i≤GradeBracket.cutoff n b
      · exact ⟨_,List.mem_cons_self,valid,h⟩
      have good := ok b List.mem_cons_self
      obtain ⟨t,y,x⟩ := ih (fun w z => ok w (List.mem_cons_of_mem b z)) b
        (fun _ => ⟨⟨lt_of_not_ge h,good.1,good.2.1⟩,good.2.2⟩)
      exact ⟨t,List.mem_cons_of_mem _ y,x⟩
  apply step (widths n m j) _ 0 (by simp)
  intro b h
  unfold ready
  unfold widths at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

/-- At a band endpoint, balance the cubic capacity against the
linear interval coefficient. Optimality is not required. -/
def tangent (i : ℕ) := (Nat.sqrt (4000000*i/361218)+1)/2

def weight (t : BandPrice) (n h a : ℕ) :=
  min (h-(n+1)/2) (max (h-tangent t.u) (min (h-tangent (floorCount n t.w)) (a/100)))

def sheet (t : BandPrice) (rs ts : List Row) (n u m j h : ℕ) :=
  let a := coeff t.w rs n m+coeff t.w ts n j
  let p := weight t n h a
  (p,settle t n a p (bill t.w rs n u m+bill t.w ts n u j))

def prices (rs ts : List Row) (n u m j h : ℕ) :=
  (bands n 0 (widths n m j)).map fun t => sheet t rs ts n u m j h

private theorem settle_le (t : BandPrice) {n i j : ℕ} (h a b : ℕ)
    (inc : j ≤ i) (lo : t.w≠0 → Dense n t.w i) (hi : i≤t.u) :
    let p := weight t n h a
    100*(p*j)+100*b≤a*i+100*settle t n a p b := by
  let p := weight t n h a
  have low : floorCount n t.w ≤ i := by
    unfold floorCount
    split
    · exact Nat.zero_le _
    next e => exact (lo e).1.le
  have high : (100*p-a)*i≤(100*p-a)*t.u := by
    exact Nat.mul_le_mul_left _ hi
  have save := Nat.mul_le_mul_left (a-100*p) low
  have paid := Nat.mul_le_mul_left (100*p) inc
  have cmp : (100*p-a)*i=100*(p*i)-a*i := by rw [Nat.sub_mul,Nat.mul_assoc]
  have eq : (a-100*p)*i=a*i-100*(p*i) := by rw [Nat.sub_mul,Nat.mul_assoc]
  rw [Nat.mul_assoc,Nat.mul_assoc] at paid
  change 100*(p*j)+100*b≤a*i+100*settle t n a p b
  unfold settle
  omega

theorem select {k z : ℕ} {G : Finset (Finset ℤ)} (law : Legal (Ground N) F) (lo : 1≤N) (sub : G⊆F)
    (paid : fitsAll L (prices rs ts N u m j h) N k h z=true) :
    ∃ (edge p f : ℕ),
      (edge≠0 → Dense N edge (StepAP F 1).card ∧ ready N edge m ∧ ready N edge j) ∧
      p≤h-(N+1)/2 ∧ fitsAt L N k h p (f+z) ∧
      100*(p*(StepAP G 1).card)+100*(bill edge rs N u m+bill edge ts N u j)≤
        (coeff edge rs N m+coeff edge ts N j)*(StepAP F 1).card+100*f := by
  obtain ⟨t,mem,side,high⟩ := chooseBand N m j (StepAP F 1).card (upper law lo)
  have q : sheet t rs ts N u m j h∈prices rs ts N u m j h :=
    List.mem_map_of_mem mem
  have fee := of_decide_eq_true (List.all_eq_true.mp paid _ q)
  have inc : (StepAP G 1).card≤(StepAP F 1).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  exact ⟨t.w,_,_,side,min_le_left ..,fee,settle_le t _ _ _ inc (fun e => (side e).1) high⟩

end JSP233.GradeGaps
