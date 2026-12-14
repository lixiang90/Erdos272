module

public import Erdos272.Counting.N850.ChainSites
public import Erdos272.Counting.N724.FlankFee

@[expose] public section
namespace JSP233.FlankTrace
open PrimitiveWindow (disjoint_sites)
open DescentTrace (segment)
open FlankCost (nonprim)
open ChainTrace (length count target runs)
open StarCompletion APGeometry APCount41 EdgeWindow SourceBridge208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

def distance (x y z : ℤ) := if z<x then (x-z).toNat else (z-y).toNat
def outside (x y : ℤ) (g q p : ℕ) (W : Finset ℤ) :=
  W.filter fun z => (z<x ∨ y<z) ∧ Nat.gcd (distance x y z) g=g/q*p ∧ (p=2 ∨ ¬2∣(g/q))

def flank (x y : ℤ) (g q p : ℕ) (W : Finset ℤ) (b : Bool) :=
  (outside x y g q p W).filter fun z => decide (x≤z)=b

theorem both (x y : ℤ) (g q p : ℕ) (W : Finset ℤ) :
    (flank x y g q p W true).card+(flank x y g q p W false).card=(outside x y g q p W).card := by
  simpa [flank] using Finset.card_filter_add_card_filter_not (s:=outside x y g q p W) (fun z => x≤z)

/-- If i sites can be reached, the i-th one must itself be reached. -/
theorem prefix_mem {g t i : ℕ} {x y : ℤ} {S : Finset ℤ} {b : Bool}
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
theorem paid_flank {x y : ℤ} {g q p : ℕ} {W S : Finset ℤ} {b : Bool}
    (gap : y-x=(g:ℤ)) (gp : 0<g) (qg : q∣g) (div : p∣q) (use : p=2 ∨ ¬2∣(g/q)) (sub : S⊆W) :
    count x y (g/q*p) S b ≤ nonprim (q/p)+(flank x y g q p W b).card := by
  let t := g/q*p
  let k := count x y t S b
  let I := Finset.Icc 1 k
  have eq : t*(q/p)=g := by unfold t;rw [Nat.mul_assoc,Nat.mul_div_cancel' div,Nat.div_mul_cancel qg]
  have dv : t∣g := ⟨q/p,eq.symm⟩
  have tp := Nat.pos_of_dvd_of_pos dv gp
  have injective : Function.Injective (target x y t b) := by
    intro i j h
    apply Nat.eq_of_mul_eq_mul_left tp
    cases b <;> simp only [target,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
  let J := I.filter (fun i => Nat.Coprime i (q/p))
  have cover : J.image (target x y t b) ⊆ flank x y g q p W b := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨mem,coprime⟩ := Finset.mem_filter.mp hi
    obtain ⟨ip,le⟩ := Finset.mem_Icc.mp mem
    have pos := Nat.mul_pos tp ip
    have good : Nat.gcd (t*i) g=t := by
      calc
        _ = Nat.gcd (t*i) (t*(q/p)) := by rw [eq]
        _ = t := by rw [Nat.gcd_mul_left,coprime.gcd_eq_one,Nat.mul_one]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨sub (prefix_mem gap dv ip le),?_,?_,use⟩,?_⟩
    · cases b <;> simp only [target,Bool.false_eq_true,ite_false,ite_true] <;> omega
    · have dist : distance x y (target x y t b i)=t*i := by
        cases b <;> simp only [target,Bool.false_eq_true,ite_false,ite_true,distance] <;> split <;> omega
      rw [dist]
      exact good
    · cases b <;> simp [target] <;> omega
  have small := Finset.card_le_card cover
  rw [Finset.card_image_of_injective _ injective] at small
  have rest : (I.filter (fun i => ¬Nat.Coprime i (q/p))).card≤nonprim (q/p) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨mem,free⟩ := Finset.mem_filter.mp hi
    obtain ⟨a,c⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a,c.trans (min_le_left ..)⟩,free⟩
  have total := Finset.card_filter_add_card_filter_not (s:=I) (fun i => Nat.Coprime i (q/p))
  have num : I.card=k := by simp [I]
  change k≤_
  dsimp only [J] at small
  omega

#print axioms paid_flank
end
end JSP233.FlankTrace
