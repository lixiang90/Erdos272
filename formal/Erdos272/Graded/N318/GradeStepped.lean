module

public import Erdos272.Graded.N318.GradeSteppedRate
public import Erdos272.Graded.N400.GradeRange

@[expose] public section
namespace JSP233.GradeTariff
open StarCompletion IntrinsicTriples208 GradeOrbit
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

def priceAt (l E : ℕ) := min (GradeRing.price l) (remote (l-1) E)

/-- The difference between consecutive prices is charged only on the
sets that do not reach the higher price. -/
def chain (l : ℕ) : List ℕ → ℕ × ℕ
  | [] => (UniformNumeric84364.value l,0)
  | E::es =>
    let p := chain l es
    (priceAt l E,p.2+(priceAt l E-p.1)*(4*E+2))

def radii := [16,12,8,6,4,3]
def pay (l : ℕ) := (chain l radii).1
def fee (n l : ℕ) := (chain l radii).2*((n-1)/l)

variable {n l : ℕ} {A : Finset (Finset ℤ)}

private theorem tableRates (lo : 26≤l) (hi : l≤44) :
    ∀ E∈radii,rate l E (priceAt l E) := by
  have all : (List.range' 26 19).all (fun k =>
      radii.all (fun E => decide (rate k E (priceAt k E))))=true := by
    iterate 6 (apply chunk 3; · as_aux_lemma => decide +kernel)
    decide +kernel
  intro E incl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all l
    (List.mem_range'_1.mpr ⟨lo,by omega⟩)) E incl)

private theorem stepped (lo : 26≤l) (hi : l≤44) (small : n≤399)
    (law : Legal (Ground n) A) (bad : ∀ S∈A,¬IsAP S) (sz : ∀ S∈A,l≤S.card)
    (es : List ℕ) (test : ∀ E∈es,rate l E (priceAt l E)) :
    (∑ S∈A,max (chain l es).1 (Pool S).card) ≤
      (∑ S∈A,(Pool S).card)+(chain l es).2*((n-1)/l) := by
  induction es with
  | nil =>
    simp only [chain,Nat.zero_mul,Nat.add_zero]
    exact Finset.sum_le_sum fun S hs => max_le
      (UniformCardPool20258.pool_floor (by omega : n≤2^18) (law.1 S hs)
        (bad S hs) (by omega : 4≤l) (by omega) (sz S hs) (le_refl _)) le_rfl
  | cons E es ih =>
    have base := ih (fun e h => test e (List.mem_cons_of_mem _ h))
    let D := A.filter (endMark l E)
    have inc : D⊆A := Finset.filter_subset _ _
    have num : D.card≤limit n l E :=
      packed (by omega) ⟨fun S h => law.1 S (inc h),fun S h T k => law.2 S (inc h) T (inc k)⟩
        (fun _ h => (Finset.mem_filter.mp h).2)
    have step (S) (hs : S∈A) :
        max (priceAt l E) (Pool S).card ≤ max (chain l es).1 (Pool S).card+
          (if endMark l E S then priceAt l E-(chain l es).1 else 0) := by
      split
      · omega
      next no =>
        have ok := le_of_not_gt fun h =>
          no (near lo hi small (law.1 S hs) (bad S hs) (sz S hs)
            (test E (List.mem_cons_self ..)) h)
        omega
    have sum := Finset.sum_le_sum step
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum
    have charge := Nat.mul_le_mul_right (priceAt l E-(chain l es).1) num
    unfold limit at charge
    rw [Nat.mul_comm ((4*E+2)*((n-1)/l)),←Nat.mul_assoc] at charge
    simp only [chain]
    rw [Nat.add_mul]
    exact sum.trans ((Nat.add_le_add base charge).trans_eq (by rw [Nat.add_assoc]))

theorem gross (lo : 26≤l) (hi : l≤44) (small : n≤399)
    (law : Legal (Ground n) A) (bad : ∀ S∈A,¬IsAP S) (sz : ∀ S∈A,l≤S.card) :
    pay l*A.card≤(∑ S∈A,(Pool S).card)+fee n l := by
  have g := stepped lo hi small law bad sz radii (tableRates lo hi)
  apply le_trans _ g
  rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun S hs => le_max_left _ _

end JSP233.GradeTariff
