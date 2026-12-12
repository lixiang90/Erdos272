module

public import Erdos272.Counting.N13000.DivisorSites
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace JSP233.PowerWindow
open scoped BigOperators
set_option autoImplicit false

abbrev Key := Σ _p : ℕ, ℕ

def levels (d : ℕ) : Finset Key := d.primeFactors.sigma fun p => Finset.Icc 1 (d.factorization p)

def weight (x : Key) := Nat.log 2 (x.1 ^ 4)

theorem level_mem {d : ℕ} {x : Key} (hd : 0<d) (pr : x.1.Prime) (exp : 1≤x.2)
    (dvd : x.1 ^ x.2 ∣ d) : x∈levels d :=
  Finset.mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pr,dvd_trans (dvd_pow_self _ (by omega : x.2≠0)) dvd,hd.ne'⟩,
    Finset.mem_Icc.mpr ⟨exp,(pr.pow_dvd_iff_le_factorization hd.ne').mp dvd⟩⟩

/-- Each available prime power consumes its prime's weight. The product
over all levels is exactly the distance, including repeated prime factors. -/
theorem capacity {d : ℕ} (pos : 0<d) (small : d≤13000) :
    ∑ x∈levels d,weight x ≤ 54 := by
  have eq : ∏ x∈levels d,x.1=d := by
    unfold levels
    rw [Finset.prod_sigma]
    simpa [Finset.prod_const,Nat.card_Icc] using (Nat.prod_primeFactors_pow_factorization pos.ne').symm
  have price : (2:ℕ)^(∑ x∈levels d,weight x) ≤ d^4 := by
    rw [←Finset.prod_pow_eq_pow_sum]
    calc
      _ ≤ ∏ x∈levels d,x.1^4 := by
        apply Finset.prod_le_prod
        intro x hx
        have h := Nat.prime_of_mem_primeFactors (Finset.mem_sigma.mp hx).1
        exact Nat.pow_log_le_self _ (pow_ne_zero _ h.ne_zero)
      _ = _ := by rw [Finset.prod_pow,eq]
  by_contra! large
  have h := (Nat.pow_le_pow_right (by decide : 0<2) (show 55≤∑ x∈levels d,weight x by omega)).trans
    (price.trans (Nat.pow_le_pow_left small 4))
  norm_num at h

#print axioms capacity
end JSP233.PowerWindow
