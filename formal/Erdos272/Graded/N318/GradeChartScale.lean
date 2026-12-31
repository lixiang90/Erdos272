module

public import Erdos272.Graded.N318.GradeChartQuote
public import Erdos272.Graded.N400.GradeRange
public import Erdos272.Graded.N400.GradeCycle

@[expose] public section
namespace JSP233.GradeChart
open GradeRange (chunk)
open HarmonicAbel29
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2500000

private def divs (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => divs x k+(x-1)/(k+1)

private theorem divs_eq (x k : ℕ) : divisors x k=divs x k := by
  unfold divisors
  induction k with
  | zero => simp [divs]
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega),divs,ih]

/-- Keep the integer parts in the left heights. The linear coefficient
is smaller than the harmonic bound at the same maximum stride. -/
theorem limits {N c L : ℕ} (hi : N≤338) (cl : c<L) (left : L≤313) :
    Harmonic L≤(633/100:ℚ) ∧ (divisors c ((N-1)/3):ℝ)≤(513/100:ℚ)*c := by
  have all : (List.range' 0 313).all (fun x =>
      decide (100*divs x 112≤513*x))=true := by
    iterate 6 (apply chunk 50; · as_aux_lemma => decide +kernel)
    decide +kernel
  have ok := of_decide_eq_true (List.all_eq_true.mp all c
    (List.mem_range'_1.mpr ⟨Nat.zero_le _,by omega⟩))
  rw [←divs_eq] at ok
  have less : divisors c ((N-1)/3)≤divisors c 112 :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc (by omega) (by omega))
  have cost : 100*(divisors c ((N-1)/3):ℝ)≤513*c :=
    by exact_mod_cast (Nat.mul_le_mul_left _ less).trans ok
  constructor
  · push_cast
    linarith only [Dual1310Harmonic.bound 313 6330 left (by decide +kernel)]
  push_cast
  linarith only [cost]

end JSP233.GradeChart
