module

public import Erdos272.Counting.N5000.EdgeWeight
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section
namespace JSP233.SpikeSigma
open EdgeWindow (afterPrime)
open scoped BigOperators
noncomputable section
set_option autoImplicit false

/-- After removing a prime power, only the least possible prime matters.
The two accumulators compare normalized divisor sums by cross multiplication. -/
def geom (p k : ℕ) := ∑ i ∈ Finset.range (k+1), p^i

def fits : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,n,p,a,b => decide (a≤b ∧ n<p)
  | fuel+1,n,p,a,b =>
    decide (a≤b) && (List.range 12).all (fun j =>
      let u := n/p^(j+1)
      decide (u=0) || fits fuel u (afterPrime p) (a*geom p (j+1)) (b*p^(j+1)))

private theorem mono {p q : ℕ} (le : p≤q) (k : ℕ) : geom q k * p^k ≤ geom p k * q^k := by
  unfold geom
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h : i≤k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc
    q^i*p^k = (q^i*p^i)*p^(k-i) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le h]
    _ ≤ (q^i*p^i)*q^(k-i) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = p^i*q^k := by rw [mul_comm (q^i),mul_assoc,← pow_add,Nat.add_sub_of_le h]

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

private theorem paid {fuel n p m a b : ℕ} (ok : fits fuel n p a b=true)
    (lo : 2≤p) (hi : n<8192) (pos : 0<m) (cap : m≤n)
    (small : ∀ r, Nat.Prime r → r∣m → p≤r) : a*(∑ d∈m.divisors,d) ≤ b*m := by
  induction fuel generalizing n p a b m with
  | zero =>
    simp only [fits,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one] using ok.1
    have pr := Nat.minFac_prime one
    have h := small _ pr (Nat.minFac_dvd m)
    have := Nat.le_of_dvd pos (Nat.minFac_dvd m)
    omega
  | succ fuel ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one] using ok.1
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
    have recBound := ih (h.resolve_left (by omega)) (by unfold afterPrime; split <;> omega)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (next_bound lo pr qp free least)
    let k := j+1
    have cop := (pr.coprime_iff_not_dvd.mpr free).pow_left k
    change a*geom p k * (∑ e∈d.divisors,e) ≤ b*p^k*d at recBound
    rw [eq, Nat.Coprime.sum_divisors_mul cop, Nat.sum_divisors_prime_pow pr]
    apply Nat.le_of_mul_le_mul_right _ low
    change a*(geom q k * (∑ e∈d.divisors,e))*p^k ≤ b*(q^k*d)*p^k
    calc
      _ = a*(∑ e∈d.divisors,e)*(geom q k*p^k) := by ring
      _ ≤ a*(∑ e∈d.divisors,e)*(geom p k*q^k) := Nat.mul_le_mul_left _ (mono qp k)
      _ = a*geom p k*(∑ e∈d.divisors,e)*q^k := by ring
      _ ≤ b*p^k*d*q^k := Nat.mul_le_mul_right _ recBound
      _ = _ := by ring

private theorem divisor_identity (g : ℕ) : (g:ℝ)*(∑ d∈g.divisors,(1:ℝ)/d) = ((∑ d∈g.divisors,d : ℕ):ℝ) := by
  rw [Finset.mul_sum,← Nat.sum_div_divisors g (fun d => d),Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')]
  ring

set_option maxRecDepth 12000 in
theorem uniform {g : ℕ} (pos : 0<g) (cap : g≤1120) :
    (∑ d∈g.divisors,(1:ℝ)/d)≤24/7 := by
  have paid' := paid (by decide +kernel : fits 5 1120 2 7 24=true)
    (by decide) (by decide) pos cap (fun _ pr _ => pr.two_le)
  have eq := divisor_identity g
  have cost : 7*((∑ d∈g.divisors,d : ℕ):ℝ)≤24*g := by exact_mod_cast paid'
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<g)
  linarith only [eq,cost]

/-- For short gaps retain the slope. The uniform estimate covers every gap from 24 on. -/
theorem linear {g : ℕ} (pos : 0<g) (cap : g≤1120) :
    (∑ d∈g.divisors,(1:ℝ)/d)≤3/2+(g:ℝ)/12 := by
  by_cases big : 24≤g
  · linarith only [uniform pos cap,show (24:ℝ)≤g by exact_mod_cast big]
  have small : (List.range 24).all (fun j => decide (12*(∑ d∈j.divisors,d)≤(18+j)*j))=true := by
    decide +kernel
  have paid := of_decide_eq_true (List.all_eq_true.mp small g (List.mem_range.mpr (by omega)))
  have cost : 12*((∑ d∈g.divisors,d : ℕ):ℝ) ≤ (18+(g:ℝ))*g := by exact_mod_cast paid
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<g)
  linarith only [divisor_identity g,cost]

#print axioms linear
#print axioms uniform
end
end JSP233.SpikeSigma
