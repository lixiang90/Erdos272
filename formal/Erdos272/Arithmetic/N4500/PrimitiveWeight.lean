module

public import Erdos272.Counting.N5000.EdgeWeight
public import Mathlib.Data.Nat.Totient

@[expose] public section
namespace JSP233.PrimitiveWindow
open scoped BigOperators
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

/-- A denominator with u prime factors and t primitive points can
support 2u one-sided changes. We charge only what these sites do not pay. -/
def price (u t : ℕ) := 5+(10*u-t)

def total (n : ℕ) (f : ℕ → ℕ → ℕ) := ∑ d∈n.divisors, f d.primeFactors.card d.totient
def Good (f : ℕ → ℕ → ℕ) := ∀ a b c d, a≤b → d≤c → f a c ≤ f b d

def expand (f : ℕ → ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, t => f u t
  | j+1, u, t => expand f p j u t + f (u+1) (p^j*(p-1)*t)

theorem grow {f : ℕ → ℕ → ℕ} (good : Good f) (p k : ℕ) : Good (expand f p k) := by
  induction k with
  | zero => simpa [Good,expand] using good
  | succ k ih =>
    intro a b c d ab dc
    simp only [expand]
    exact Nat.add_le_add (ih a b c d ab dc)
      (good _ _ _ _ (Nat.succ_le_succ ab) (Nat.mul_le_mul_left _ dc))

theorem split_cost {p q m : ℕ} (pr : q.Prime) (free : ¬q∣m) (le : p≤q)
    (k : ℕ) {f : ℕ → ℕ → ℕ} (good : Good f) :
    total (q^k*m) f ≤ total m (expand f p k) := by
  let A := (q^k*m).divisors
  let B := (q^k).divisors ×ˢ m.divisors
  let g (d:ℕ) := f d.primeFactors.card d.totient
  have cover (d) (hd : d∈A) : ∃ i∈B,i.1*i.2=d := by
    obtain ⟨div,nz⟩ := Nat.mem_divisors.mp hd
    obtain ⟨l,r,hl,hr,h⟩ := Nat.dvd_mul.mp div
    refine ⟨(l,r),Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hl,pow_ne_zero _ pr.ne_zero⟩,
      Nat.mem_divisors.mpr ⟨hr,right_ne_zero_of_mul nz⟩⟩,?_⟩
    exact h
  have bound : (∑ d∈A,g d)≤∑ i∈B,g (i.1*i.2) := by
    have point (d) (hd : d∈A) : g d ≤ ∑ i∈B, if i.1*i.2=d then g d else 0 := by
      obtain ⟨i,hi,eq⟩ := cover d hd
      apply le_trans _ (Finset.single_le_sum (f:=fun j : ℕ×ℕ => if j.1*j.2=d then g d else 0)
        (fun _ _ => Nat.zero_le _) hi)
      rw [ite_eq_left eq]
    apply (Finset.sum_le_sum point).trans
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    simp only [Finset.sum_ite_eq]
    split <;> omega
  apply bound.trans
  dsimp only [B,g,total]
  rw [Finset.sum_product_right]
  apply Finset.sum_le_sum
  intro d hd
  have nd := (Nat.pos_of_mem_divisors hd).ne'
  have cop := (Nat.Prime.coprime_iff_not_dvd pr).mpr
    (fun h => free (dvd_trans h (Nat.dvd_of_mem_divisors hd)) : ¬q∣d)
  rw [Nat.sum_divisors_prime_pow pr]
  clear bound cover A B
  induction k with
  | zero => simp [expand]
  | succ k ih =>
    rw [Finset.sum_range_succ,expand]
    apply Nat.add_le_add ih
    rw [Nat.totient_mul (cop.pow_left _),Nat.totient_prime_pow_succ pr,
      Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) nd,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) pr]
    apply good
    · have num := Finset.card_union_le ({q}:Finset ℕ) d.primeFactors
      rw [Finset.card_singleton] at num
      omega
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left le k) (Nat.sub_le_sub_right le 1))

def fits : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ) → Bool
  | 0,n,p,f => decide (f 0 1≤500 ∧ n<p)
  | fuel+1,n,p,f =>
    decide (f 0 1≤500) && (List.range 12).all (fun j =>
      let u := n/p^(j+1)
      decide (u=0) || fits fuel u (afterPrime p) (expand f p (j+1)))

private theorem next_bound {p q m : ℕ} (lo : 2≤p) (pr : q.Prime) (qp : p≤q)
    (free : ¬q∣m) (small : ∀ r, r.Prime → r∣m → q≤r) :
    ∀ r, r.Prime → r∣m → afterPrime p≤r := by
  intro r hr div
  have h := small r hr div
  have ne : q≠r := by rintro rfl; exact free div
  unfold afterPrime
  split
  · omega
  have oq := pr.eq_two_or_odd
  have or' := hr.eq_two_or_odd
  omega

private theorem paid {fuel n p m : ℕ} {f : ℕ → ℕ → ℕ} (ok : fits fuel n p f=true)
    (good : Good f) (lo : 2≤p) (hi : n<8192) (pos : 0<m) (cap : m≤n)
    (small : ∀ r, Nat.Prime r → r∣m → p≤r) : total m f ≤ 500 := by
  induction fuel generalizing n p f m with
  | zero =>
    simp only [fits,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one,total] using ok.1
    have pr := Nat.minFac_prime one
    have h := small _ pr (Nat.minFac_dvd m)
    have := Nat.le_of_dvd pos (Nat.minFac_dvd m)
    omega
  | succ fuel ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one,total] using ok.1
    let q := m.minFac
    have pr : q.Prime := Nat.minFac_prime one
    have qm : q∣m := Nat.minFac_dvd m
    have qp := small q pr qm
    obtain ⟨k,d,free,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' q pr.ne_one
    have md : d∣m := by rw [eq]; exact dvd_mul_left _ _
    have dp := Nat.pos_of_dvd_of_pos md pos
    have kp : k≠0 := by
      rintro rfl
      simp only [pow_zero,one_mul] at eq
      exact free (eq ▸ qm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp
    have power := Nat.pow_le_pow_left qp (j+1)
    have size : p^(j+1)*d≤n := (Nat.mul_le_mul_right d power).trans (eq ▸ cap)
    have low := pow_pos (show 0<p by omega) (j+1)
    have up : d≤n/p^(j+1) := (Nat.le_div_iff_mul_le low).mpr (by rwa [mul_comm])
    have fit : j<12 := by
      by_contra! bad
      have big : 8192≤p^(j+1) := calc
        8192 = 2^13 := by decide
        _ ≤ p^13 := Nat.pow_le_pow_left lo _
        _ ≤ p^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.le_mul_of_pos_right (p^(j+1)) dp
      omega
    have h := List.all_eq_true.mp ok.2 j (List.mem_range.mpr fit)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    have least (r) (hr : Nat.Prime r) (rd : r∣d) : q≤r :=
      Nat.minFac_le_of_dvd hr.two_le (dvd_trans rd md)
    rw [eq]
    apply (split_cost pr free qp _ good).trans
    exact ih (h.resolve_left (by omega)) (grow good _ _) (by unfold afterPrime; split <;> omega)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (next_bound lo pr qp free least)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem uniform {g : ℕ} (pos : 0<g) (cap : g≤4999) : total g price ≤ 500 :=
  paid (m:=g) (by decide +kernel : fits 6 4999 2 price=true)
    (by unfold Good price; intros; omega) (by decide) (by decide) pos cap (fun _ pr _ => pr.two_le)

#print axioms uniform
end
end JSP233.PrimitiveWindow
