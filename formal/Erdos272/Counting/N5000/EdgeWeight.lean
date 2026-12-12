module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Erdos272.Counting.APCount41

@[expose] public section
namespace JSP233.EdgeWindow
open StarCompletion APGeometry APCount41
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def cost (n a b : ℕ) := ∑ d∈n.divisors, (a+b*d.primeFactors.card)

/-- After taking out the exact power p^k we have k+1 choices for the
exponent of p, with at most one additional prime in k of those choices. -/
theorem split_cost {p m : ℕ} (hp : p.Prime) (k a b : ℕ) :
    cost (p^k*m) a b ≤ cost m ((k+1)*a+k*b) ((k+1)*b) := by
  let A := (p^k*m).divisors
  let B := (p^k).divisors ×ˢ m.divisors
  let f (d:ℕ) := a+b*d.primeFactors.card
  have cover (d) (hd : d∈A) : ∃ i∈B,i.1*i.2=d := by
    obtain ⟨div,nz⟩ := Nat.mem_divisors.mp hd
    obtain ⟨l,r,hl,hr,h⟩ := Nat.dvd_mul.mp div
    refine ⟨(l,r),Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hl,pow_ne_zero _ hp.ne_zero⟩,
      Nat.mem_divisors.mpr ⟨hr,right_ne_zero_of_mul nz⟩⟩,?_⟩
    exact h
  have bound : (∑ d∈A,f d)≤∑ i∈B,f (i.1*i.2) := by
    have point (d) (hd : d∈A) : f d ≤ ∑ i∈B, if i.1*i.2=d then f d else 0 := by
      obtain ⟨i,hi,eq⟩ := cover d hd
      apply le_trans _ (Finset.single_le_sum (f:=fun j : ℕ×ℕ => if j.1*j.2=d then f d else 0)
        (fun _ _ => Nat.zero_le _) hi)
      rw [ite_eq_left eq]
    apply (Finset.sum_le_sum point).trans
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    simp only [Finset.sum_ite_eq]
    split <;> omega
  apply bound.trans
  dsimp only [B,f,cost]
  rw [Finset.sum_product_right]
  apply Finset.sum_le_sum
  intro d hd
  have nd := (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ']
  simp only [pow_zero,one_mul]
  have less : (∑ j∈Finset.range k,(a+b*(p^(j+1)*d).primeFactors.card)) ≤
      ∑ _j∈Finset.range k,(a+b*(1+d.primeFactors.card)) := by
    apply Finset.sum_le_sum
    intro j _
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) nd,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp]
    have num := Finset.card_union_le ({p}:Finset ℕ) d.primeFactors
    rw [Finset.card_singleton] at num
    exact Nat.add_le_add_left (Nat.mul_le_mul_left b num) _
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at less
  nlinarith only [less]

def afterPrime (p : ℕ) := if p=2 then 3 else p+2

/-- This check branches over exponent sequences. Only the lower bound for
each successive prime matters, so no primes or separations are enumerated. -/
def fits (K : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, p, a, _ => decide (a≤K ∧ n<p)
  | fuel+1, n, p, a, b =>
    decide (a≤K) && (List.range 12).all (fun j =>
      let u := n/p^(j+1)
      decide (u=0) || fits K fuel u (afterPrime p) ((j+2)*a+(j+1)*b) ((j+2)*b))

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

private theorem paid {fuel n p a b K m : ℕ} (ok : fits K fuel n p a b=true)
    (lo : 2≤p) (hi : n<8192) (pos : 0<m) (cap : m≤n)
    (small : ∀ r, Nat.Prime r → r∣m → p≤r) : cost m a b ≤ K := by
  induction fuel generalizing n p a b m with
  | zero =>
    simp only [fits,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one,cost] using ok.1
    have pr := Nat.minFac_prime one
    have h := small _ pr (Nat.minFac_dvd m)
    have := Nat.le_of_dvd pos (Nat.minFac_dvd m)
    omega
  | succ fuel ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases one : m=1
    · simpa [one,cost] using ok.1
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
    apply (split_cost pr _ a b).trans
    exact ih (h.resolve_left (by omega)) (by unfold afterPrime; split <;> omega)
      (lt_of_le_of_lt (Nat.div_le_self ..) hi) dp up (next_bound lo pr qp free least)

set_option maxRecDepth 8000 in
theorem uniform {g : ℕ} (pos : 0<g) (cap : g≤5599) : cost g 1 2 ≤ 356 :=
  paid (m:=g) (by decide +kernel : fits 356 6 5599 2 1 2=true) (by decide) (by decide)
    pos cap (fun _ pr _ => pr.two_le)

#print axioms uniform
end
end JSP233.EdgeWindow
