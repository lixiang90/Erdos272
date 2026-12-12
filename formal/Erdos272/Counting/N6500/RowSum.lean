module

public import Erdos272.Counting.N6500.RowPivot

@[expose] public section
namespace JSP233.RowWindow
open scoped BigOperators
set_option autoImplicit false

open TripleWindow (span)
def count (n a k : ℕ) := (n-1)/(2*a)-(n-1)/edge a k
def saving (n a k top : ℕ) := count n a k*(n-allowance a k top*k)

/-- The eligible steps form one interval. Its double lies strictly beyond
that interval, so a saving for two steps can never be used twice. -/
theorem settle {n a k top : ℕ} (pos : 0<a)
    (fee price : ℕ → ℕ)
    (base : ∀ d∈Finset.Icc 1 ((n-1)/a),fee d≤price d)
    (pair : ∀ d,0<d → 2*d*a<n → n≤d*span a k →
      fee d+fee (2*d)+n≤price d+price (2*d)+allowance a k top*k) :
    (∑ d∈Finset.Icc 1 ((n-1)/a),fee d)+saving n a k top ≤
      ∑ d∈Finset.Icc 1 ((n-1)/a),price d := by
  let D := Finset.Icc 1 ((n-1)/a)
  let E := Finset.Ioc ((n-1)/edge a k) ((n-1)/(2*a))
  let f := fun d : ℕ => 2*d
  let rest := fun d => price d-fee d
  have ep : 0<edge a k := (show 0<2*a by omega).trans_le (le_max_left ..)
  have cuts (d : ℕ) (h : d∈E) : 0<d ∧ 2*d*a<n ∧ n≤d*span a k := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp h
    have dz : 0<d := (Nat.zero_le _).trans_lt lo
    have nz : 0<n := by
      by_contra! h
      have : n=0 := by omega
      simp [this] at hi
      omega
    have u := (Nat.le_div_iff_mul_le (by omega : 0<2*a)).mp hi
    rw [show d*(2*a)=2*d*a by ring] at u
    have b : n-1<d*edge a k := lt_of_not_ge (fun bad => (not_le_of_gt lo) ((Nat.le_div_iff_mul_le ep).mpr bad))
    rw [edge,max_def] at b
    split at b
    · exact ⟨by omega,by omega,by omega⟩
    · rw [show d*(2*a)=2*d*a by ring] at b
      omega
  have sub : E∪E.image f⊆D := by
    intro d hd
    apply Finset.mem_Icc.mpr
    rw [Nat.le_div_iff_mul_le pos]
    rcases Finset.mem_union.mp hd with h|h
    · obtain ⟨left,right,_⟩ := cuts d h
      rw [Nat.mul_assoc] at right
      omega
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨left,right,_⟩ := cuts i hi
      dsimp [f]; omega
  have dis : Disjoint E (E.image f) := by
    apply Finset.disjoint_left.mpr
    intro d hd hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    have big := (cuts i hi).2.2
    have le : span a k≤4*a := by unfold span; omega
    have inc := Nat.mul_le_mul_left i le
    rw [show i*(4*a)=2*f i*a by dsimp [f]; ring] at inc
    have := (cuts (f i) hd).2.1
    omega
  have payment (d) (h : d∈E) : n-allowance a k top*k ≤ rest d+rest (f d) := by
    obtain ⟨hp,inside,outside⟩ := cuts d h
    have := pair d hp inside outside
    dsimp [rest,f]
    omega
  have net : saving n a k top ≤ ∑ d∈D,rest d := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _) :
      (∑ d∈E∪E.image f,rest d)≤∑ d∈D,rest d)
    rw [Finset.sum_union dis,Finset.sum_image (by
      intro i _ j _ eq
      change 2*i=2*j at eq
      omega),←Finset.sum_add_distrib]
    simpa only [E,Finset.sum_const,smul_eq_mul,Nat.card_Ioc,saving,count] using Finset.sum_le_sum payment
  apply (Nat.add_le_add_left net (∑ d∈D,fee d)).trans
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun d hd => (Nat.add_sub_of_le (base d hd)).le)

#print axioms settle
end JSP233.RowWindow
