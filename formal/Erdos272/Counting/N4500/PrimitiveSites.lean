module

public import Erdos272.Counting.N5000.EdgeFailure
public import Mathlib.Data.Nat.Totient

@[expose] public section
namespace JSP233.PrimitiveWindow
open EdgeWindow
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false

/-- Sites in the open-right segment with denominator q in lowest terms.
The gcd with the distance is their common step. -/
def sites (x : ℤ) (g q : ℕ) (W : Finset ℤ) :=
  W.filter (fun z => Nat.gcd g (z-x).toNat=g/q)

theorem paid_sites {x y : ℤ} {g q : ℕ} {W : Finset ℤ} (gap : y-x=(g:ℤ)) (gp : 0<g)
    (div : q∣g) (full : Reach x y (g/q) W) : q.totient ≤ (sites x g q W).card := by
  let h := g/q
  have hq : h*q=g := Nat.div_mul_cancel div
  have pos : 0<h := Nat.div_pos (Nat.le_of_dvd gp div) (Nat.pos_of_dvd_of_pos div gp)
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => x+↑(h*j))
  · intro j hj
    obtain ⟨l,cp⟩ := Finset.mem_filter.mp hj
    have lt := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp l) pos
    rw [hq] at lt
    apply Finset.mem_filter.mpr
    rw [add_sub_cancel_left,Int.toNat_natCast]
    constructor
    · apply full (x+↑(h*j)) (le_trans (min_le_left _ _) (by omega))
        (le_trans (by omega : x+↑(h*j)≤y) (le_max_right _ _))
      rw [add_sub_cancel_left]
      exact_mod_cast (dvd_mul_right h j)
    · change Nat.gcd g (h*j)=h
      calc
        _ = Nat.gcd (h*q) (h*j) := by rw [hq]
        _ = h := by rw [Nat.gcd_mul_left,cp.gcd_eq_one,mul_one]
  · intro i _ j _ eq
    have r : h*i=h*j := by exact_mod_cast add_left_cancel eq
    exact Nat.eq_of_mul_eq_mul_left pos r

theorem disjoint_sites {g : ℕ} (gp : 0<g) (x : ℤ) (W : Finset ℤ) :
    (∑ q∈g.divisors,(sites x g q W).card) ≤ W.card := by
  have dis : Set.Pairwise (↑g.divisors) (fun q r => Disjoint (sites x g q W) (sites x g r W)) := by
    intro q hq r hr ne
    apply Finset.disjoint_left.mpr
    intro z a b
    have eq := (Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2
    have dq := Nat.dvd_of_mem_divisors hq
    have dr := Nat.dvd_of_mem_divisors hr
    have pos := Nat.div_pos (Nat.le_of_dvd gp dq) (Nat.pos_of_dvd_of_pos dq gp)
    apply ne
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Nat.div_mul_cancel dq,eq,Nat.div_mul_cancel dr]
  rw [←Finset.card_biUnion dis]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨q,_,u⟩ := Finset.mem_biUnion.mp hz
  exact (Finset.mem_filter.mp u).1

/-- Write an edge at t,p in terms of the finer denominator q. -/
theorem reindex {g t p : ℕ} (pos : 0<g) (tg : t∈g.divisors) (pt : p∈t.primeFactors) :
    ∃ q∈g.divisors, p∈q.primeFactors ∧ g/q*p=t := by
  have dv := Nat.dvd_of_mem_primeFactors pt
  have tp := Nat.pos_of_mem_divisors tg
  let h := t/p
  have hp : h*p=t := Nat.div_mul_cancel dv
  have hh := Nat.div_pos (Nat.le_of_dvd tp dv) (Nat.pos_of_dvd_of_pos dv tp)
  obtain ⟨z,hz⟩ := Nat.dvd_of_mem_divisors tg
  let q := p*z
  have eq : h*q=g := by dsimp only [q]; rw [←mul_assoc,hp,hz]
  have qp : q≠0 := right_ne_zero_of_mul (show h*q≠0 by rw [eq]; exact pos.ne')
  refine ⟨q,Nat.mem_divisors.mpr ⟨⟨h,by rw [mul_comm,eq]⟩,pos.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pt,dvd_mul_right _ _,qp⟩,?_⟩
  rw [←eq,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero qp),hp]

#print axioms paid_sites
end
end JSP233.PrimitiveWindow
