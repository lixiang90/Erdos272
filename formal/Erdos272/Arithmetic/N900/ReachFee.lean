module

public import Erdos272.Arithmetic.N1200.DescentPrice

@[expose] public section
namespace JSP233.ReachCost
open scoped BigOperators
open SpikeWeight (extra fits)
open EdgeWindow (afterPrime)
noncomputable section
set_option autoImplicit false

/-- At denominator q the step on a failed edge is at least twice
g/q. Count the available sites on both sides of the anchors together. -/
def room (g q : ℕ) := (948-g)/(g/q*2)
def fee (g q u t : ℕ) := max (if 2≤u then 5 else 0)
  (min (10*u-(if 2∣q then 2 else 0)) (room g q*u)-t)
def peaks : List (ℕ × ℕ) := [(180,24),(360,23),(420,20),(120,17),(240,14),(210,1)]
def whole (g n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∑ q∈n.divisors, f g q q.primeFactors.card q.totient
def bill (g : ℕ) := whole g g fee

def Good (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  ∀ g q a b, a≤b → ∀ t, f g q a t ≤ f g q b t

def enrich (f : ℕ → ℕ → ℕ → ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, g, q, u, t => f g q u t
  | j+1, g, q, u, t => enrich f p j g q u t + f g (p^(j+1)*q) (u+1) (p^j*(p-1)*t)

theorem grow {f : ℕ → ℕ → ℕ → ℕ → ℕ} (good : Good f) (p k : ℕ) : Good (enrich f p k) := by
  induction k with
  | zero => simpa [Good,enrich] using good
  | succ k ih =>
    intro g q a b ab t
    rw [enrich,enrich]
    exact Nat.add_le_add (ih _ _ _ _ ab _) (good _ _ _ _ (Nat.succ_le_succ ab) _)

theorem split_cost {p m : ℕ} (pr : p.Prime) (free : ¬p∣m) (n k : ℕ)
    {f : ℕ → ℕ → ℕ → ℕ → ℕ} (good : Good f) :
    whole n (p^k*m) f ≤ whole n m (enrich f p k) := by
  let A := (p^k*m).divisors
  let B := (p^k).divisors ×ˢ m.divisors
  let g (d:ℕ) := f n d d.primeFactors.card d.totient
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
  dsimp only [B,g,whole]
  rw [Finset.sum_product_right]
  apply Finset.sum_le_sum
  intro d hd
  have nd := (Nat.pos_of_mem_divisors hd).ne'
  have cop := (Nat.Prime.coprime_iff_not_dvd pr).mpr
    (fun h => free (dvd_trans h (Nat.dvd_of_mem_divisors hd)) : ¬p∣d)
  rw [Nat.sum_divisors_prime_pow pr]
  clear bound cover A B
  induction k with
  | zero => simp [enrich]
  | succ k ih =>
    rw [Finset.sum_range_succ,enrich]
    apply Nat.add_le_add ih
    rw [Nat.totient_mul (cop.pow_left _),Nat.totient_prime_pow_succ pr,
      Nat.primeFactors_mul (pow_ne_zero _ pr.ne_zero) nd,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) pr]
    apply good
    have num := Finset.card_union_le ({p}:Finset ℕ) d.primeFactors
    rw [Finset.card_singleton] at num
    omega

end
end JSP233.ReachCost
