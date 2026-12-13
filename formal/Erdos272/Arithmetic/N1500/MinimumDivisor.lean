module

public import Erdos272.Counting.N8500.FibreExterior
public import Erdos272.Arithmetic.EndpointEval131

@[expose] public section
namespace JSP233.MinimumDivisor
open scoped BigOperators
set_option autoImplicit false

/-- Integral weights are rounded down only once per step. -/
def scale : ℕ := 100000000

def weights : ℕ → ℕ
  | 0 => 0
  | d+1 => weights d + scale/(d+1)

def short (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => short n i + n/(i+2)*(scale/(i+2))

def long (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => long n j + (weights (n/(j+1)) - weights 40)

def price (n : ℕ) := short n 39 + long n (n/41)

def check (n : ℕ) : Bool :=
  let s := price n
  decide (64500000*n ≤ s+520000000) && (decide (n<900) || decide (s+295000000 ≤ 64500000*n))

def block (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block n i && check (n+i)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem passed : block 0 1600 = true := by decide +kernel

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

theorem bounds (n : ℕ) (hi : n<1600) :
    64500000*n ≤ price n+520000000 ∧ (900≤n → price n+295000000 ≤ 64500000*n) := by
  have h := of_block 0 1600 n (by omega) (by omega) passed
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,fun big => h.2.resolve_left (by omega)⟩

private theorem short_eq (n k : ℕ) :
    short n k = ∑ d ∈ Finset.Icc 2 (k+1), n/d*(scale/d) := by
  induction k with
  | zero => simp [short]
  | succ k ih => rw [short, Finset.sum_Icc_succ_top (by omega : 2≤k+1+1), ih]

private theorem weights_eq (k : ℕ) : weights k = ∑ d ∈ Finset.Icc 1 k, scale/d := by
  induction k with
  | zero => simp [weights]
  | succ k ih => rw [weights, Finset.sum_Icc_succ_top (by omega : 1≤k+1), ih]

private theorem long_eq (n k : ℕ) :
    long n k = ∑ j ∈ Finset.Icc 1 k, (weights (n/j) - weights 40) := by
  induction k with
  | zero => simp [long]
  | succ k ih => rw [long, Finset.sum_Icc_succ_top (by omega : 1≤k+1), ih]

private theorem split {a b k : ℕ} (lo : a≤k) (hi : k≤b) (f : ℕ → ℕ) :
    (∑ d ∈ Finset.Icc a b, f d) = (∑ d ∈ Finset.Icc a k, f d) + ∑ d ∈ Finset.Icc (k+1) b, f d := by
  have eq : Finset.Icc a b = Finset.Icc a k ∪ Finset.Icc (k+1) b := by
    ext d; simp only [Finset.mem_Icc,Finset.mem_union]; omega
  rw [eq,Finset.sum_union (by rw [Finset.disjoint_left]; simp only [Finset.mem_Icc]; omega)]

/-- Reorder the long steps by their positive multiples. Only the two sides of
    a hyperbola have to be evaluated. -/
theorem exact_sum (n : ℕ) (hi : n<1600) :
    price n = ∑ d ∈ Finset.Icc 2 1600, n/d*(scale/d) := by
  rw [price,short_eq,long_eq,split (a:=2) (b:=1600) (k:=40) (by decide) (by decide)]
  rw [Nat.add_left_cancel_iff]
  have row (j : ℕ) (hj : j ∈ Finset.Icc 1 (n/41)) :
      weights (n/j) - weights 40 = ∑ d ∈ Finset.Icc 41 1600, if j*d≤n then scale/d else 0 := by
    obtain ⟨pos,le⟩ := Finset.mem_Icc.mp hj
    have mn : 40≤n/j := by
      rw [Nat.le_div_iff_mul_le (by omega : 0<j),Nat.mul_comm]
      have := (Nat.le_div_iff_mul_le (by decide : 0<41)).mp le
      omega
    have mx : n/j ≤ 1600 := (Nat.div_le_self _ _).trans (by omega)
    have eq : (Finset.Icc 41 1600).filter (fun d => j*d≤n) = Finset.Icc 41 (n/j) := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_Icc,Nat.le_div_iff_mul_le (by omega : 0<j),Nat.mul_comm d j]
      have imp : j*d≤n → d≤1600 := fun h => le_trans ((Nat.le_div_iff_mul_le (by omega : 0<j)).mpr (by rwa [Nat.mul_comm])) mx
      omega
    rw [weights_eq,weights_eq,split (by decide : 1≤40) mn,Nat.add_sub_cancel_left,←Finset.sum_filter,eq]
  rw [Finset.sum_congr rfl row,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have pd := (Finset.mem_Icc.mp hd).1
  have le : n/d≤n/41 := Nat.div_le_div_left pd (by decide)
  have eq : (Finset.Icc 1 (n/41)).filter (fun j => j*d≤n) = Finset.Icc 1 (n/d) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_Icc]
    rw [←Nat.le_div_iff_mul_le (by omega : 0<d)]
    omega
  rw [←Finset.sum_filter,eq,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]

noncomputable section

def total (n : ℕ) : ℝ := ∑ d ∈ Finset.Icc 2 1600, ((n/d:ℕ):ℝ)/d

private theorem rounded (n : ℕ) (hi : n<1600) :
    (price n:ℝ) ≤ 100000000*total n ∧ 100000000*total n ≤ (price n:ℝ)+2560000 := by
  have one (d : ℕ) (hd : d∈Finset.Icc 2 1600) :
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
  rw [exact_sum n hi,total]
  exact ⟨h,k.trans (by gcongr; norm_num)⟩

theorem window {a b : ℕ} (ab : a<b) (lo : 900≤b) (hi : b<1600) :
    total b-total a ≤ (129/200)*((b:ℝ)-a-1)+3 := by
  have lower : 64500000*(a:ℝ) ≤ price a+520000000 := by
    exact_mod_cast (bounds a (by omega)).1
  have upper : (price b:ℝ)+295000000 ≤ 64500000*b := by
    exact_mod_cast (bounds b hi).2 lo
  linarith only [lower,upper,(rounded a (by omega)).1,(rounded b hi).2]

#print axioms window
end
end JSP233.MinimumDivisor
