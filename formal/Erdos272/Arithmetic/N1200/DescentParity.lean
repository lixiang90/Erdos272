module

public import Erdos272.Arithmetic.N1600.SpikeWeight
public import Erdos272.Counting.N2100.ExclusiveMass

@[expose] public section
namespace JSP233.DescentPrice
open PrimitiveWindow (total Good expand grow split_cost)
open scoped BigOperators
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

/-- When q has just one prime divisor, two divisors of q cannot be
coprime unless one of them is 1. For even q reserve the two exterior
sites at distance 2g/q, one on each side. -/
def fee (k b u t : ℕ) := max (if 2≤u then k else 0) (k*(2*u)-(t+b))
def price (k q : ℕ) := fee k (if 2∣q then 2 else 0) q.primeFactors.card q.totient
def bill (k g : ℕ) := ∑ q∈g.divisors, price k q

theorem monotone (k b : ℕ) : Good (fee k b) := by
  intro x y a c h le
  have := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 h)
  unfold fee
  split_ifs <;> omega

def halves (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, t => fee k 0 u t
  | j+1, u, t => halves k j u t + fee k 2 (u+1) (2^j*t)

theorem grows (k j : ℕ) : Good (halves k j) := by
  induction j with
  | zero => exact monotone k 0
  | succ j ih =>
    intro x y a c h le
    rw [halves,halves]
    exact Nat.add_le_add (ih x y a c h le)
      (monotone k 2 _ _ _ _ (Nat.succ_le_succ h) (Nat.mul_le_mul_left _ le))

theorem first (k j m : ℕ) (free : ¬2∣m) :
    bill k (2^j*m) ≤ total m (halves k j) := by
  have pr : Nat.Prime 2 := by decide
  let A := (2^j*m).divisors
  let B := (2^j).divisors ×ˢ m.divisors
  let g := price k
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
    (fun h => free (dvd_trans h (Nat.dvd_of_mem_divisors hd)) : ¬2∣d)
  rw [Nat.sum_divisors_prime_pow pr]
  clear bound cover A B
  induction j with
  | zero =>
    have notEven : ¬2∣d := fun h => free (dvd_trans h (Nat.dvd_of_mem_divisors hd))
    simp [halves,price,notEven]
  | succ j ih =>
    rw [Finset.sum_range_succ,halves]
    apply Nat.add_le_add ih
    have even : 2∣2^(j+1)*d := dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero j)) _
    rw [price,ite_eq_left even,Nat.totient_mul (cop.pow_left _),Nat.totient_prime_pow_succ pr,
      Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) nd,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) pr]
    apply monotone
    · have num := Finset.card_union_le ({2}:Finset ℕ) d.primeFactors
      rw [Finset.card_singleton] at num
      omega
    · simp

#print axioms first
end
end JSP233.DescentPrice
