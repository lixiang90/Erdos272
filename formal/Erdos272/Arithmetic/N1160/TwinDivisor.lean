module

public import Erdos272.Arithmetic.N1310.Dual1310Divisor

@[expose] public section
namespace JSP233.TwinDivisor
open Dual1310Divisor
open MinimumDivisor (scale short price)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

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

theorem window {a b : ℕ} (ab : a<b) (lo : 720≤b) (hi : b<1360) :
    total 1 b-total 1 a ≤ (129/200)*((b:ℝ)-a-1)+283/100 := by
  by_cases high : 800≤b
  · exact (Dual1310Divisor.window ab (by omega) hi).1 high
  have small : (List.range 80).all (fun i =>
      decide (price (720+i)+283000000 ≤ 64500000*(720+i)))=true := by decide +kernel
  have v : price b+283000000≤64500000*b := by
    have hh := List.all_eq_true.mp small (b-720) (List.mem_range.mpr (by omega))
    rw [show 720+(b-720)=b by omega] at hh
    exact of_decide_eq_true hh
  have lower : 64500000*(a:ℝ)≤price a+498000000 := by exact_mod_cast (bounds a (by omega)).1
  have upper : (price b:ℝ)+283000000≤64500000*b := by exact_mod_cast v
  linarith only [lower,upper,(rounded (m:=1) a (MinimumDivisor.exact_sum a (by omega)) (by omega)).1,
    (rounded (m:=1) b (MinimumDivisor.exact_sum b (by omega)) (by omega)).2]

#print axioms window
end
end JSP233.TwinDivisor
