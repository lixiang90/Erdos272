module

public import Erdos272.Counting.N1600.SpikePair
public import Erdos272.Arithmetic.N1200.DescentPrice

@[expose] public section
namespace JSP233.DescentTrace
open PrimitiveWindow (paid_sites disjoint_sites reindex sites)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

theorem missing_composite {x y : ℤ} {S : Finset ℤ} {g q : ℕ}
    (gp : 0<g) (qg : q∣g) (m : Missing x y g S (g/q)) : 2≤q.primeFactors.card := by
  obtain ⟨absent,d,e,D,E,de⟩ := m
  let h := g/q
  have hg : h*q=g := Nat.div_mul_cancel qg
  have hp : 0<h := Nat.div_pos (Nat.le_of_dvd gp qg) (Nat.pos_of_dvd_of_pos qg gp)
  obtain ⟨a,rfl⟩ : h∣d := by rw [show h=d.gcd e from de.symm]; exact Nat.gcd_dvd_left d e
  obtain ⟨b,rfl⟩ : h∣e := by rw [show h=(h*a).gcd e from de.symm]; exact Nat.gcd_dvd_right (h*a) e
  have one : a.gcd b=1 := by
    rw [Nat.gcd_mul_left] at de
    exact Nat.eq_of_mul_eq_mul_left hp (de.trans (Nat.mul_one h).symm)
  have find {r : ℕ} (inc : Contains x y g S (h*r)) : r.minFac∈q.primeFactors := by
    have ne : r≠1 := by
      rintro rfl
      exact absent (by simpa only [mul_one] using inc.2)
    have div : h*r∣h*q := by rw [hg]; exact inc.1
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ne,
      dvd_trans (Nat.minFac_dvd r) (Nat.dvd_of_mul_dvd_mul_left hp div),
      (Nat.pos_of_dvd_of_pos qg gp).ne'⟩
  have p := find D
  refine Finset.one_lt_card.mpr ⟨a.minFac,p,b.minFac,find E,?_⟩
  intro eq
  have dv := Nat.dvd_gcd (Nat.minFac_dvd a) (eq.symm ▸ Nat.minFac_dvd b : a.minFac∣b)
  rw [one] at dv
  exact (Nat.prime_of_mem_primeFactors p).ne_one (Nat.eq_one_of_dvd_one dv)

/-- A boundary change at step t reaches one more coarse site
beyond the corresponding end of the anchor segment. -/
theorem beyond {x y : ℤ} {g t p : ℕ} {S : Finset ℤ} {b : Bool}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (tg : t∣g) (ev : Break x y S t p b) :
    (if b then y+(t:ℤ) else x-(t:ℤ))∈S := by
  obtain ⟨reach,z,side,d,fill,no⟩ := ev
  have pos := Nat.pos_of_dvd_of_pos tg gp
  have dy : (t:ℤ)∣y-x := by rw [gap];exact_mod_cast tg
  cases b
  · have lt : z<x := by simpa using side
    have low := Int.le_of_dvd (sub_pos.mpr lt) (show (t:ℤ)∣x-z by rw [←neg_sub]; exact dvd_neg.mpr d)
    change x-(t:ℤ)∈S
    apply fill _ (by omega) (by omega)
    rw [show x-(t:ℤ)-x=-(t:ℤ) by omega]
    simp
  · have le : x≤z := by simpa using side
    have hi : y<z := by
      by_contra! h
      exact no (fun w l u m => reach w (by omega) (by omega) m)
    have d' : (t:ℤ)∣z-y := by rw [show z-y=z-x-(y-x) by omega]; exact dvd_sub d dy
    have low := Int.le_of_dvd (sub_pos.mpr hi) d'
    change y+(t:ℤ)∈S
    apply fill _ (by omega) (by omega)
    rw [show y+(t:ℤ)-x=y-x+(t:ℤ) by omega]
    exact dvd_add dy (dvd_refl _)

def outside (x y : ℤ) (g q : ℕ) (W : Finset ℤ) :=
  W.filter fun z => z=x-↑(g/q*2) ∨ z=y+↑(g/q*2)

def segment (x y : ℤ) (W : Finset ℤ) := W.filter fun z => x≤z ∧ z≤y

/-- For p=2 the map from denominators to exterior distances is
injective. The interior and exterior sites can be paid together. -/
theorem distinct {x y : ℤ} {g : ℕ} (gap : y-x=(g:ℤ)) (gp : 0<g) (W : Finset ℤ) :
    (∑ q∈g.divisors,((sites x g q (segment x y W)).card+(outside x y g q W).card)) ≤ W.card := by
  let edge := fun q => outside x y g q W
  have pos {q} (h : q∈g.divisors) : 0<g/q :=
    Nat.div_pos (Nat.le_of_dvd gp (Nat.dvd_of_mem_divisors h)) (Nat.pos_of_mem_divisors h)
  have dis : Set.Pairwise (↑g.divisors) (fun q r => Disjoint (edge q) (edge r)) := by
    intro q hq r hr ne
    apply Finset.disjoint_left.mpr
    intro z h h'
    have a := (Finset.mem_filter.mp h).2
    have b := (Finset.mem_filter.mp h').2
    have eq : g/q=g/r := by have := pos hq; have := pos hr; omega
    apply ne
    apply Nat.eq_of_mul_eq_mul_left (pos hq)
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hq),eq,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr)]
  have inc : g.divisors.biUnion edge⊆W\segment x y W := by
    intro z hz
    obtain ⟨q,hq,mem⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨zw,e⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_sdiff.mpr ⟨zw,fun h => by have := (Finset.mem_filter.mp h).2; have := pos hq; omega⟩
  rw [Finset.sum_add_distrib,←Finset.card_biUnion dis]
  apply (Nat.add_le_add (disjoint_sites gp _ _) (Finset.card_le_card inc)).trans
  rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card (show segment x y W⊆W from Finset.filter_subset _ _)]

#print axioms missing_composite
#print axioms distinct
end
end JSP233.DescentTrace
