module

public import Erdos272.Arithmetic.N850.ChainDivisor

@[expose] public section
namespace JSP233.TwoMarksDivisor
open MinimumDivisor (scale short price)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4900000

open Dual1310Divisor (total)
open ChainDivisor (tail checkAt check block passed)
private theorem of_block (n k i : ℕ) (lo : n ≤ i) (hi : i < n+k) (ok : block n k = true) :
    check i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [block,Bool.and_eq_true] at ok
    by_cases lt : i < n+k
    · exact ih lt ok.1
    rw [show i=n+k by omega]
    exact ok.2

private theorem valid (n : ℕ) (hi : n<900) :
    checkAt n 1 64500000 466 255=true ∧
    checkAt n 2 39500000 441 255=true ∧
    checkAt n 3 28388888 419 255=true ∧
    checkAt n 4 22138888 400 255=true ∧
    checkAt n 6 15361111 376 253=true ∧
    checkAt n 11 8696780 339 240=true := by
  have h := of_block 0 900 n (by omega) (by omega) passed
  simpa only [check,Bool.and_eq_true,and_assoc] using h

private theorem short_eq (n k : ℕ) :
    short n k = ∑ d ∈ Finset.Icc 2 (k+1), n/d*(scale/d) := by
  induction k with
  | zero => simp [short]
  | succ k ih => rw [short, Finset.sum_Icc_succ_top (by omega : 2≤k+1+1), ih]

private theorem split {a b k : ℕ} (lo : a≤k) (hi : k≤b) (f : ℕ → ℕ) :
    (∑ d ∈ Finset.Icc a b, f d) = (∑ d ∈ Finset.Icc a k, f d) + ∑ d ∈ Finset.Icc (k+1) b, f d := by
  have eq : Finset.Icc a b = Finset.Icc a k ∪ Finset.Icc (k+1) b := by
    ext d; simp only [Finset.mem_Icc,Finset.mem_union]; omega
  rw [eq,Finset.sum_union (by rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega)]

private theorem exact_tail (m n : ℕ) (lo : 1≤m) (small : m≤11) (hi : n<900) :
    tail n m = ∑ d∈Finset.Icc (m+1) 1600, n/d*(scale/d) := by
  rw [tail,MinimumDivisor.exact_sum n (by omega)]
  by_cases eq : m=1
  · subst m; simp [short]
  rw [split (k:=m) (by omega) (by omega),short_eq,show m-1+1=m by omega,Nat.add_sub_cancel_left]

noncomputable section
private theorem rounded {m t : ℕ} (n : ℕ) (eq : t=∑ d∈Finset.Icc (m+1) 1600,n/d*(scale/d)) (hi : n<1600) :
    (t:ℝ) ≤ 100000000*total m n ∧ 100000000*total m n ≤ (t:ℝ)+2560000 := by
  have one (d : ℕ) (hd : d∈Finset.Icc (m+1) 1600) :
      ((n/d*(scale/d):ℕ):ℝ) ≤ 100000000*(((n/d:ℕ):ℝ)/d) ∧
      100000000*(((n/d:ℕ):ℝ)/d) ≤ ((n/d*(scale/d):ℕ):ℝ)+1600 := by
    have pos : 0<d := by have := (Finset.mem_Icc.mp hd).1; omega
    have dp : 0<(d:ℝ) := by exact_mod_cast pos
    have left : ((scale/d:ℕ):ℝ)*d≤100000000 := by exact_mod_cast Nat.div_mul_le_self scale d
    have right : (100000000:ℝ)≤(((scale/d:ℕ):ℝ)+1)*d := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (scale/d)) |>.le
    have mx : ((n/d:ℕ):ℝ)≤1600 := by exact_mod_cast (Nat.div_le_self n d).trans (show n≤1600 by omega)
    have nn := Nat.cast_nonneg (α:=ℝ) (n/d)
    rw [Nat.cast_mul,←mul_div_assoc,le_div_iff₀ dp,div_le_iff₀ dp]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left left nn,mul_le_mul_of_nonneg_left right nn,
      mul_le_mul_of_nonneg_right mx dp.le]
  have h := Finset.sum_le_sum fun d hd => (one d hd).1
  have k := Finset.sum_le_sum fun d hd => (one d hd).2
  rw [Finset.sum_add_distrib, Finset.sum_const,Nat.card_Icc,nsmul_eq_mul,←Nat.cast_sum,←Finset.mul_sum] at k
  rw [←Nat.cast_sum,←Finset.mul_sum] at h
  rw [eq,total]
  have count : ((1600+1-(m+1):ℕ):ℝ)≤1600 := by exact_mod_cast (show 1600+1-(m+1)≤1600 by omega)
  exact ⟨h,k.trans (by linarith only [count])⟩


/-- Only the left endpoint needs a new estimate. At a below 110
its floor sum loses at most 2.10, instead of the global 3.39. -/
theorem narrow {a b : ℕ} (ab : a<b) (lo : 350≤b) (hi : b<900) (small : a<110) :
    total 11 b-total 11 a ≤
    (129/200-85758209/153679680)*((b:ℝ)-a-1)+316/100-196/100-13/10 := by
  have ok : (List.range 110).all (fun n => decide (8696780*n≤tail n 11+210000000))=true :=
    by decide +kernel
  have lft : 8696780*(a:ℝ)≤tail a 11+210000000 := by
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp ok a (List.mem_range.mpr small))
  have bound := of_decide_eq_true (valid b hi).2.2.2.2.2
  have rgt : (tail b 11:ℝ)+240000000≤8696780*b := by exact_mod_cast bound.2 lo
  have diff : (a:ℝ)+1≤b := by exact_mod_cast ab
  linarith only [diff,lft,rgt,(rounded a (exact_tail 11 a (by decide) (by decide) (by omega)) (by omega)).1,
    (rounded b (exact_tail 11 b (by decide) (by decide) hi) (by omega)).2]

#print axioms narrow
end
end JSP233.TwoMarksDivisor
