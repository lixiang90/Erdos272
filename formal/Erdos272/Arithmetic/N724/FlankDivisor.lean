module

public import Erdos272.Retention.N1310.Dual1310Steps

@[expose] public section
namespace JSP233.FlankDivisor
open MinimumDivisor (scale short price)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4900000

open Dual1310Divisor (total)
def tail (n m : ℕ) := price n - short n (m-1)
/-- Subtract 0.0012 times the argument from the error at each end.
The correction is larger on the right, so the slope bound still holds
and the difference of the residual errors is smaller. -/
def checkAt (n m d l h : ℕ) := decide (d*n≤tail n m+100000*l ∧
  (211≤n → tail n m+100000*h≤d*n))

def check (n : ℕ) : Bool :=
  checkAt n 1 64380000 3798 2052 &&
  checkAt n 2 39380000 3548 2052 &&
  checkAt n 3 28268888 3326 2052 &&
  checkAt n 4 22018888 3138 2002 &&
  checkAt n 6 15241111 2880 2002 &&
  checkAt n 11 8576780 2453 1883

def block (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block n i && check (n+i)

theorem passed : block 0 736 = true := by decide +kernel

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

private theorem valid (n : ℕ) (hi : n<736) :
    checkAt n 1 64380000 3798 2052=true ∧
    checkAt n 2 39380000 3548 2052=true ∧
    checkAt n 3 28268888 3326 2052=true ∧
    checkAt n 4 22018888 3138 2002=true ∧
    checkAt n 6 15241111 2880 2002=true ∧
    checkAt n 11 8576780 2453 1883=true := by
  have h := of_block 0 736 n (by omega) (by omega) passed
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

private theorem exact_tail (m n : ℕ) (lo : 1≤m) (small : m≤11) (hi : n<736) :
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

private theorem margin {m d l h a b : ℕ} {z u : ℝ}
    (ab : a<b) (lo : 211≤b) (hi : b<736)
    (test : ∀ n, n<736 → checkAt n m d l h=true)
    (dim : 1≤m ∧ m≤11)
    (norm : (d:ℝ)≤100000000*(129/200-z) ∧
      d+100000*(l:ℝ)+2560000≤100000*h+100000000*(316/100-u)) :
    total m b-total m a ≤ (129/200-z)*((b:ℝ)-a-1)+316/100-u := by
  have floor := of_decide_eq_true (test a (by omega))
  have ceil := of_decide_eq_true (test b hi)
  have lft : (d:ℝ)*a≤tail a m+100000*l := by exact_mod_cast floor.1
  have rgt : (tail b m:ℝ)+100000*h≤d*b := by exact_mod_cast ceil.2 lo
  have diff : (a:ℝ)+1≤b := by exact_mod_cast ab
  have slope := mul_le_mul_of_nonneg_right norm.1 (show 0≤(b:ℝ)-a-1 by linarith only [diff])
  linarith only [norm.2,slope,lft,rgt,(rounded a (exact_tail m a dim.1 dim.2 (by omega)) (by omega)).1,
    (rounded b (exact_tail m b dim.1 dim.2 hi) (by omega)).2]

def gain (z : ℝ) : ℝ :=
  if z=0 then 74/100 else if z=1/4 then 124/100 else if z=13/36 then 157/100 else
  if z=61/144 then 177/100 else if z=61/144+1/25+1/36 then 210/100 else 247/100

theorem short_window {a b m : ℕ} {z : ℝ} (spec : FocalExterior.Spec m z)
    (ab : a<b) (lo : 211≤b) (hi : b<736) :
    total m b-total m a ≤ (129/200-z)*((b:ℝ)-a-1)+316/100-gain z := by
  rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact margin ab lo hi (fun n h => (valid n h).1) (by decide) (by norm_num [gain])
  · exact margin ab lo hi (fun n h => (valid n h).2.1) (by decide) (by norm_num [gain])
  · exact margin ab lo hi (fun n h => (valid n h).2.2.1) (by decide) (by norm_num [gain])
  · exact margin ab lo hi (fun n h => (valid n h).2.2.2.1) (by decide) (by norm_num [gain])
  · exact margin ab lo hi (fun n h => (valid n h).2.2.2.2.1) (by decide) (by norm_num [gain])
  · exact margin ab lo hi (fun n h => (valid n h).2.2.2.2.2) (by decide) (by norm_num [gain])

#print axioms short_window
end
end JSP233.FlankDivisor
