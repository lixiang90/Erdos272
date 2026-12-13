module

public import Erdos272.Arithmetic.N1310.Dual1310Divisor

@[expose] public section
namespace JSP233.JointDivisor
open Dual1310Divisor
open MinimumDivisor (scale short price)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

private def high (n : ℕ) := price n - short n 4

private def valid (n : ℕ) := decide
  (64500000*n ≤ price n+474100000 ∧
   (55≤n → n<580 → high n+173000000≤18000000*n ∧ 18000000*n≤high n+292300000))

private theorem valid_at (n : ℕ) (h : n<1160) : valid n = true := by
  have ok : (List.range 1160).all valid = true := by decide +kernel
  exact List.all_eq_true.mp ok n (List.mem_range.mpr h)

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

private theorem exact_high (n : ℕ) (hi : n<580) :
    high n = ∑ d∈Finset.Icc 6 1600, n/d*(scale/d) := by
  rw [high,MinimumDivisor.exact_sum n (by omega),split (k:=5) (by decide) (by decide),
    short_eq,Nat.add_sub_cancel_left]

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

theorem window {a b : ℕ} (ab : a<b) (lo : 720≤b) (hi : b<1160) :
    total 1 b-total 1 a ≤ (129/200)*((b:ℝ)-a-1)+260/100 := by
  have v : price b+283000000≤64500000*b := by
    by_cases big : 800≤b
    · exact (bounds b (by omega)).2.2.1 big
    have small : (List.range 80).all (fun i =>
        decide (price (720+i)+283000000 ≤ 64500000*(720+i)))=true := by decide +kernel
    have hh := List.all_eq_true.mp small (b-720) (List.mem_range.mpr (by omega))
    rw [show 720+(b-720)=b by omega] at hh
    exact of_decide_eq_true hh
  have lower : 64500000*(a:ℝ)≤price a+474100000 := by
    exact_mod_cast (of_decide_eq_true (valid_at a (by omega))).1
  have upper : (price b:ℝ)+283000000≤64500000*b := by exact_mod_cast v
  linarith only [lower,upper,(rounded (m:=1) a (MinimumDivisor.exact_sum a (by omega)) (by omega)).1,
    (rounded (m:=1) b (MinimumDivisor.exact_sum b (by omega)) (by omega)).2]

/-- Halving both endpoints preserves the entire even tail. -/
theorem half {a b : ℕ} (lo : 110≤a) (ab : a<b) (hi : b<1160) :
    (45/1000)*((b:ℝ)-a-1) ≤ (total 5 (b/2)-total 5 (a/2))/2+62/100 := by
  have A : (high (a/2):ℝ)+173000000≤18000000*((a/2:ℕ):ℝ) := by
    exact_mod_cast ((of_decide_eq_true (valid_at (a/2) (by omega))).2 (by omega) (by omega)).1
  have B : 18000000*((b/2:ℕ):ℝ)≤high (b/2)+292300000 := by
    exact_mod_cast ((of_decide_eq_true (valid_at (b/2) (by omega))).2 (by omega) (by omega)).2
  have x : 2*((a/2:ℕ):ℝ)≤a := by exact_mod_cast (show 2*(a/2)≤a by omega)
  have y : (b:ℝ)≤2*((b/2:ℕ):ℝ)+1 := by exact_mod_cast (show b≤2*(b/2)+1 by omega)
  linarith only [A,B,x,y,(rounded (m:=5) (a/2) (exact_high _ (by omega)) (by omega)).2,
    (rounded (m:=5) (b/2) (exact_high _ (by omega)) (by omega)).1]

#print axioms half
#print axioms window
end
end JSP233.JointDivisor
