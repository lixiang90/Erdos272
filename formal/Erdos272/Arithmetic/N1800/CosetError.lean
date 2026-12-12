module

public import Erdos272.Counting.N1900.PairedRow
public import Erdos272.Counting.N1900.PairedFamily

@[expose] public section
namespace JSP233.CosetError
open TotientRows208 EndpointEval131
open scoped Classical BigOperators
set_option autoImplicit false

def cost (n : ℕ) := d1Eval n+1+n/2-(2*n+d1Eval (n/2))
def rowSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => rowSum n i+cost (n/(i+1))

noncomputable def loss (c : ℕ) : ℝ := ∑ d∈Finset.Icc 1 c, PairedRow.error (c/d)

private theorem nonneg (b : ℕ) : 0≤PairedRow.error b := by
  simpa [PairedRow.error] using PairedRow.mono (Nat.zero_le b)

theorem loss_mono {a b : ℕ} (ab : a≤b) : loss a≤loss b :=
  (Finset.sum_le_sum (s:=Finset.Icc 1 a) (fun d _ => PairedRow.mono ((show a/d≤b/d from Nat.div_le_div_right ab)))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ab) (fun _ _ _ => nonneg _))

private theorem exactCost {n : ℕ} (h : 1≤n) : (cost n:ℝ)=2*PairedRow.error n := by
  have eq := PairedRow.identity h
  have hp : 2*n+d1Eval (n/2)≤d1Eval n+1+n/2 := by
    exact_mod_cast (show 2*(n:ℝ)+d1Eval (n/2)≤d1Eval n+1+((n/2:ℕ):ℝ) by linarith only [eq,nonneg n])
  rw [cost,Nat.cast_sub hp]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [eq]

private theorem eval (n : ℕ) : (rowSum n (n/4):ℝ)=2*loss n := by
  have same (k : ℕ) : rowSum n k=∑ d∈Finset.Icc 1 k,cost (n/d) := by
    induction k with
    | zero => simp [rowSum]
    | succ k ih => rw [rowSum,Finset.sum_Icc_succ_top (by omega : 1≤k+1),ih]
  have eq : (∑d∈Finset.Icc 1 (n/4),cost (n/d))=∑d∈Finset.Icc 1 n,cost (n/d) := by
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self ..))
    intro d hd miss
    simp only [Finset.mem_Icc] at hd miss
    have lo : 1≤n/d := (Nat.le_div_iff_mul_le hd.1).mpr (by simpa using hd.2)
    have hi : n/d<4 := (Nat.div_lt_iff_lt_mul hd.1).mpr (by omega)
    have h : n/d=1 ∨ n/d=2 ∨ n/d=3 := by omega
    rcases h with h|h|h <;> rw [h] <;> decide +kernel
  rw [same,eq,Nat.cast_sum,loss,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h := Finset.mem_Icc.mp hd
  exact exactCost ((Nat.le_div_iff_mul_le h.1).mpr (by simpa using h.2))

/-- A right endpoint bounds every earlier sum in its block. -/
def tests (rate top : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (top<a)
  | a, b::bs => decide (5*rowSum b (b/4)≤rate*a) && tests rate top (b+1) bs

private theorem bound (rate top : ℕ) (bs : List ℕ) {c a : ℕ}
    (lo : a≤c) (hi : c≤top) (ok : tests rate top a bs=true) : loss c≤rate*(c:ℝ)/10 := by
  induction bs generalizing a with
  | nil => simp only [tests,decide_eq_true_eq] at ok; omega
  | cons b bs ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases le : c≤b
    · have h : 5*(rowSum b (b/4):ℝ)≤rate*(c:ℝ) := by
        exact_mod_cast ok.1.trans (Nat.mul_le_mul_left rate lo)
      linarith only [h,eval b,loss_mono le]
    exact ih (by omega) ok.2

set_option maxHeartbeats 4800000
set_option maxRecDepth 20000

theorem narrow {c : ℕ} (lo : 1≤c) (hi : c≤640) : loss c≤32*(c:ℝ)/10 :=
  bound 32 640 [14,56,125,214,305,389,461,521,569,605,629,640] lo hi (by decide +kernel)

#print axioms narrow
open HarmonicAbel29
theorem tight {c L : ℕ} (hc : 1≤c) (cl : c≤L) (lim : L≤640)
    (h : Harmonic L≤709/100) : PairedMiddle.Budget c L (-6) := by
  refine ⟨by omega,by norm_num,?_⟩
  change loss c + _ + _ ≤ _
  linarith only [narrow hc (cl.trans lim),Nat.cast_nonneg (α:=ℝ) c,
    mul_le_mul_of_nonneg_left ((harmonic_mono cl).trans h) (Nat.cast_nonneg (α:=ℝ) c)]

end JSP233.CosetError
