module

public import Erdos272.Arithmetic.N1500.MinimumDivisor

@[expose] public section
namespace JSP233.Dual1310Divisor
open MinimumDivisor (scale short price)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

/-- Keep the same hyperbola sum for the first step and the eleventh. -/
def tail (n : ℕ) := price n - short n 10

def check (n : ℕ) : Bool :=
  let s := price n
  let t := tail n
  decide (64500000*n ≤ s+498000000 ∧ 8696781*n ≤ t+361000000 ∧
    (800≤n → s+283000000 ≤ 64500000*n) ∧ (500≤n → t+262000000 ≤ 8696781*n))

def block (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block n i && check (n+i)

theorem passed : block 0 1360 = true := by decide +kernel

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

theorem bounds (n : ℕ) (hi : n<1360) :
    64500000*n ≤ price n+498000000 ∧ 8696781*n ≤ tail n+361000000 ∧
      (800≤n → price n+283000000 ≤ 64500000*n) ∧ (500≤n → tail n+262000000 ≤ 8696781*n) := by
  exact of_decide_eq_true (of_block 0 1360 n (by omega) (by omega) passed)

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

private theorem exact_tail (n : ℕ) (hi : n<1360) :
    tail n = ∑ d∈Finset.Icc 12 1600, n/d*(scale/d) := by
  rw [tail,MinimumDivisor.exact_sum n (by omega),split (k:=11) (by decide) (by decide),
    short_eq,Nat.add_sub_cancel_left]

noncomputable section
def total (m n : ℕ) : ℝ := ∑ d∈Finset.Icc (m+1) 1600, ((n/d:ℕ):ℝ)/d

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

theorem window {a b : ℕ} (ab : a<b) (lo : 500≤b) (hi : b<1360) :
    (800≤b → total 1 b-total 1 a ≤ (129/200)*((b:ℝ)-a-1)+283/100) ∧
    total 11 b-total 11 a ≤ (129/200-85758209/153679680)*((b:ℝ)-a-1)+114/100 := by
  have ba := bounds a (by omega)
  have bb := (bounds b hi).2.2
  constructor
  · intro big
    have lower : 64500000*(a:ℝ)≤price a+498000000 := by exact_mod_cast ba.1
    have upper : (price b:ℝ)+283000000≤64500000*b := by exact_mod_cast bb.1 big
    linarith only [lower,upper,(rounded (m:=1) a (MinimumDivisor.exact_sum a (by omega)) (by omega)).1,
      (rounded (m:=1) b (MinimumDivisor.exact_sum b (by omega)) (by omega)).2]
  · have lower : 8696781*(a:ℝ)≤tail a+361000000 := by exact_mod_cast ba.2.1
    have upper : (tail b:ℝ)+262000000≤8696781*b := by exact_mod_cast bb.2 lo
    linarith only [lower,upper,(rounded (m:=11) a (exact_tail a (by omega)) (by omega)).1,
      (rounded (m:=11) b (exact_tail b hi) (by omega)).2,show (b:ℝ)≤1360 by exact_mod_cast hi.le,Nat.cast_nonneg (α:=ℝ) a]

#print axioms window
end
end JSP233.Dual1310Divisor
