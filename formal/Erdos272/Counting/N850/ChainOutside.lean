module

public import Erdos272.Counting.N850.ChainSites

@[expose] public section
namespace JSP233.ChainTrace
open PrimitiveWindow (disjoint_sites)
open DescentTrace (segment)
open ChainCost (nonprim)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def distance (x y z : ℤ) := if z<x then (x-z).toNat else (z-y).toNat
def outside (x y : ℤ) (g q : ℕ) (W : Finset ℤ) :=
  W.filter fun z => (z<x ∨ y<z) ∧ Nat.gcd (distance x y z) g=g/q*2

def flank (x y : ℤ) (g q : ℕ) (W : Finset ℤ) (b : Bool) :=
  (outside x y g q W).filter fun z => decide (x≤z)=b

theorem both (x y : ℤ) (g q : ℕ) (W : Finset ℤ) :
    (flank x y g q W true).card+(flank x y g q W false).card=(outside x y g q W).card := by
  simpa [flank] using Finset.card_filter_add_card_filter_not (s:=outside x y g q W) (fun z => x≤z)

theorem slots {x y : ℤ} {t : ℕ} {S : Finset ℤ} {b : Bool} :
    count x y t S b ≤ min 5 (length x y b/t) := by
  apply min_le_min_left
  apply (Finset.card_le_card (Finset.filter_subset ..)).trans
  simp

/-- If i sites can be reached, the i-th one must itself be reached. -/
private theorem prefix_mem {g t i : ℕ} {x y : ℤ} {S : Finset ℤ} {b : Bool}
    (gap : y-x=(g:ℤ)) (tg : t∣g) (ip : 1≤ i)
    (le : i≤count x y t S b) : target x y t b i∈S := by
  by_contra missing
  have sub : runs x y t S b⊆Finset.Icc 1 (i-1) := by
    intro j hj
    obtain ⟨bounds,reach⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bounds).1,?_⟩
    by_contra! bad
    have len := Nat.mul_le_mul_left t (by omega : i≤j)
    have div : (t:ℤ)∣(↑(t*i):ℤ) := by exact_mod_cast dvd_mul_right t i
    have dy : (t:ℤ)∣y-x := by rw [gap];exact_mod_cast tg
    apply missing
    cases b
    · change x-↑(t*i)∈S
      change Reach x (x-↑(t*j)) t S at reach
      apply reach _ (by omega) (by omega)
      rw [show x-↑(t*i)-x=-(↑(t*i):ℤ) by omega]
      exact dvd_neg.mpr div
    · change y+↑(t*i)∈S
      change Reach x (y+↑(t*j)) t S at reach
      apply reach _ (by omega) (by omega)
      rw [show y+↑(t*i)-x=y-x+↑(t*i) by omega]
      exact dvd_add dy div
  have bound := Finset.card_le_card sub
  rw [Nat.card_Icc] at bound
  unfold count at le
  omega

/-- Coprime indices identify their step directly from the distance.
This prevents duplicate charges, even with different denominators. -/
theorem paid_flank {x y : ℤ} {g q : ℕ} {W S : Finset ℤ} {b : Bool}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (qg : q∣g) (even : 2∣q) (sub : S⊆W) :
    count x y (g/q*2) S b ≤ nonprim (q/2)+(flank x y g q W b).card := by
  let t := g/q*2
  let k := count x y t S b
  let I := Finset.Icc 1 k
  have eq : t*(q/2)=g := by unfold t;rw [Nat.mul_assoc,Nat.mul_div_cancel' even,Nat.div_mul_cancel qg]
  have dv : t∣g := ⟨q/2,eq.symm⟩
  have tp := Nat.pos_of_dvd_of_pos dv gp
  have injective : Function.Injective (target x y t b) := by
    intro i j h
    apply Nat.eq_of_mul_eq_mul_left tp
    cases b <;> simp only [target,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
  let J := I.filter (fun i => Nat.Coprime i (q/2))
  have cover : J.image (target x y t b) ⊆ flank x y g q W b := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨mem,coprime⟩ := Finset.mem_filter.mp hi
    obtain ⟨ip,le⟩ := Finset.mem_Icc.mp mem
    have pos := Nat.mul_pos tp ip
    have good : Nat.gcd (t*i) g=t := by
      calc
        _ = Nat.gcd (t*i) (t*(q/2)) := by rw [eq]
        _ = t := by rw [Nat.gcd_mul_left,coprime.gcd_eq_one,Nat.mul_one]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨sub (prefix_mem gap dv ip le),?_,?_⟩,?_⟩
    · cases b <;> simp only [target,Bool.false_eq_true,ite_false,ite_true] <;> omega
    · have dist : distance x y (target x y t b i)=t*i := by
        cases b <;> simp only [target,Bool.false_eq_true,ite_false,ite_true,distance] <;> split <;> omega
      rw [dist]
      exact good
    · cases b <;> simp [target] <;> omega
  have small := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ injective] at small
  have rest : (I.filter (fun i => ¬Nat.Coprime i (q/2))).card≤nonprim (q/2) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨mem,free⟩ := Finset.mem_filter.mp hi
    obtain ⟨a,c⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a,c.trans (min_le_left ..)⟩,free⟩
  have total := Finset.card_filter_add_card_filter_not (s:=I) (fun i => Nat.Coprime i (q/2))
  have num : I.card=k := by simp [I]
  change k≤_
  dsimp only [J] at small
  omega

/-- For p=2 the map from denominators to the gcd of exterior distance and gap is
injective. The interior and exterior sites can be paid together. -/
theorem distinct {x y : ℤ} {g : ℕ} (gap : y-x=(g:ℤ)) (gp : 0<g) (W : Finset ℤ) :
    (∑ q∈g.divisors,((PrimitiveWindow.sites x g q (segment x y W)).card+(outside x y g q W).card)) ≤ W.card := by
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

#print axioms paid_flank
#print axioms distinct
end
end JSP233.ChainTrace
