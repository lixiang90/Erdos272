module

public import Erdos272.Counting.N13000.DivisorSites
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace JSP233.DivisorWindow
open scoped BigOperators
set_option autoImplicit false

/-- Completing the four small primes costs at most eleven per missing
prime. Every other prime in the distance contributes at least eleven. -/
theorem five {d : ℕ} (hd : 0<d) (small : d<25410) : d.primeFactors.card≤5 := by
  let P := d.primeFactors
  let A : Finset ℕ := {2,3,5,7}
  let T := P∪A
  have pa : P⊆T := Finset.subset_union_left
  have ta : A⊆T := Finset.subset_union_right
  have upper : (∏ x∈T,x) ≤ 11^(T\P).card*d := by
    rw [←Finset.prod_sdiff pa]
    apply Nat.mul_le_mul _ (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
    have bound (x : ℕ) (hx : x∈T\P) : x≤11 := by
      have m := (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
      omega
    simpa using Finset.prod_le_prod' (s:=T\P) (f:=id) (g:=fun _ => 11) bound
  have lower : 11^(T\A).card*210 ≤ ∏ x∈T,x := by
    rw [←Finset.prod_sdiff ta]
    have eq : (∏ x∈A,x)=210 := by decide
    rw [eq]
    apply Nat.mul_le_mul_right
    have bound (x : ℕ) (hx : x∈T\A) : 11≤x := by
      obtain ⟨m,nm⟩ := Finset.mem_sdiff.mp hx
      have pr := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp m).resolve_right nm : x∈d.primeFactors)
      by_contra! sm
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at nm
      interval_cases x <;> first | omega | norm_num at pr
    simpa using Finset.prod_le_prod' (s:=T\A) (f:=fun _ => 11) (g:=id) bound
  change P.card≤5
  by_contra! many
  have h1 := Finset.card_sdiff_add_card_eq_card pa
  have h2 := Finset.card_sdiff_add_card_eq_card ta
  have four : A.card=4 := by decide
  have e : (T\P).card+2≤(T\A).card := by omega
  have h := Nat.pow_le_pow_right (by decide : 0<11) e
  have big := (Nat.mul_le_mul_right 210 h).trans (lower.trans upper)
  rw [pow_add,mul_assoc] at big
  have res := le_of_mul_le_mul_left big (by positivity)
  omega

#print axioms five
end JSP233.DivisorWindow
