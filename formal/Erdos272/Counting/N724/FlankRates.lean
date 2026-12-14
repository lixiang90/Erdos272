module

public import Erdos272.Counting.N724.FlankDisjoint

@[expose] public section
namespace JSP233.FlankTrace
open FlankCost (bit nonprim room price)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem split_at {q p r a : ℕ} {f : ℕ → ℕ} {D : Finset ℕ}
    (iff : p∈D ↔ p∣q) (le : p∈D → f p≤r+a) :
    (D.erase p).card=D.card-bit q p ∧
      (∑ i∈D,f i)≤(∑ i∈D.erase p,f i)+(if p∣q then r else 0)+a := by
  unfold bit
  by_cases div : p∣q
  · have h := iff.mpr div
    rw [Finset.card_erase_of_mem h,ite_eq_left div,ite_eq_left div]
    exact ⟨rfl,(Finset.sum_erase_add _ f h).symm.le.trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (le h) _)⟩
  have n : p∉D := mt iff.mp div
  rw [ite_eq_right div,ite_eq_right div,Finset.erase_eq_of_notMem n]
  omega

theorem price_cap {g q a c : ℕ} {f : ℕ → ℕ}
    (qp : 0<q) (all : ∀ p∈q.primeFactors,f p≤room g q p)
    (even : 2∈q.primeFactors → f 2≤2*nonprim (q/2)+a)
    (triple : ¬2∣(g/q) → 3∈q.primeFactors → f 3≤2*nonprim (q/3)+c) :
    (∑ p∈q.primeFactors,f p)≤min (10*q.primeFactors.card) (price g q q.primeFactors.card)+(a+c) := by
  have crude : (∑ p∈q.primeFactors,f p)≤10*q.primeFactors.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (all p hp).trans (min_le_left ..)
  let D := q.primeFactors.erase 2
  let E := D.erase 3
  have iff2 : 2∈q.primeFactors ↔ 2∣q := ⟨Nat.dvd_of_mem_primeFactors,
    fun h => Nat.mem_primeFactors.mpr ⟨by decide,h,qp.ne'⟩⟩
  have iff3 : 3∈D ↔ 3∣q := ⟨fun h => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h),
    fun h => Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h,qp.ne'⟩⟩⟩
  obtain ⟨cd,s2⟩ := split_at (f:=f) (r:=min (room g q 2) (2*nonprim (q/2))) (a:=a) iff2
    (fun h => by have := all 2 h; have := even h; omega)
  obtain ⟨ce,s3⟩ := split_at (f:=f)
    (r:=if 2∣(g/q) then room g q 3 else min (room g q 3) (2*nonprim (q/3))) (a:=c) iff3 (by
      intro h
      have v := Finset.mem_of_mem_erase h
      have := all 3 v
      split
      · omega
      next odd => have := triple odd v; omega)
  have rest : (∑ p∈E,f p)≤E.card*room g q 5 := by
    rw [←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨n3,m⟩ := Finset.mem_erase.mp hp
    obtain ⟨n2,h⟩ := Finset.mem_erase.mp m
    have pr := Nat.prime_of_mem_primeFactors h
    have low : 5≤p := by have := pr.eq_two_or_odd; have := pr.two_le; omega
    apply (all p h).trans
    apply min_le_min_left
    by_cases pos : 0<g/q
    · exact Nat.div_le_div_left (Nat.mul_le_mul_left _ low) (by omega)
    simp [Nat.eq_zero_of_not_pos pos]
  change D.card=_ at cd
  change E.card=_ at ce
  rw [ce,cd] at rest
  dsimp only [E,D] at rest s3
  unfold price
  omega

open ChainTrace (count target)

/-- Even if the original indexing interval went up to 949, the last
paid site must belong to the current ground. -/
def length (x y : ℤ) (b : Bool) : ℕ := if b then (735-y).toNat else (x-1).toNat

theorem slots {x y : ℤ} {t g : ℕ} {S : Finset ℤ} {b : Bool}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (tg : t∣g) (sub : S⊆Ground 735) :
    count x y t S b ≤ min 5 (length x y b/t) := by
  apply le_min (min_le_left ..)
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos tg gp)).mpr
  change count x y t S b * t ≤ length x y b
  rw [Nat.mul_comm]
  by_cases h : 1≤count x y t S b
  · have m := (mem_ground _ _).mp (sub (prefix_mem gap tg h le_rfl))
    cases b <;> simp only [target,length,ite_true,Bool.false_eq_true,ite_false] at m ⊢ <;> omega
  rw [show count x y t S b=0 by omega,Nat.mul_zero]
  omega

theorem space {x y : ℤ} {g q p : ℕ} {f : Bool → ℕ}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (left : 1≤x) (right : y≤735)
    (qg : q∣g) (hp : p∈q.primeFactors)
    (bound : ∀ b, f b ≤ min 5 (length x y b/(g/q*p))) :
    f true+f false≤room g q p := by
  have pos := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd gp qg) (Nat.pos_of_dvd_of_pos qg gp))
    (Nat.prime_of_mem_primeFactors hp).pos
  have low (b) := le_min_iff.mp (bound b)
  apply le_min (Nat.add_le_add (low true).1 (low false).1)
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.add_mul]
  apply (Nat.add_le_add ((Nat.le_div_iff_mul_le pos).mp (low true).2)
    ((Nat.le_div_iff_mul_le pos).mp (low false).2)).trans
  simp only [length,ite_true,Bool.false_eq_true,ite_false]
  omega

#print axioms price_cap
end
end JSP233.FlankTrace
