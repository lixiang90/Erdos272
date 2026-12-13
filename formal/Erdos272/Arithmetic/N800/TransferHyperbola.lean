module

public import Erdos272.Resources.NoHighTerminalResource208

@[expose] public section
namespace JSP233.TransferLeft
open scoped BigOperators Finset
set_option autoImplicit false

/-- A left witness at distance k times the odd number 2r−1 has k≥2.
The two parts of the hyperbola use only 30 and 11 reciprocal bounds. -/
def labels (c : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 c).product (Finset.Icc 1 c)).filter fun w => w.1*(2*w.2-1)≤c

private theorem rounded (c k : ℕ) (pos : 0<k) :
    10000*(c/k) ≤ ((9999+k)/k)*c := by
  have h : 10000≤(9999+k)/k*k := by
    have := Nat.div_add_mod (9999+k) k
    have := Nat.mod_lt (9999+k) pos
    rw [Nat.mul_comm _ k]
    omega
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [Nat.mul_assoc,Nat.mul_comm k]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self c k))

private theorem rows (c : ℕ) :
    20000*((labels c).filter fun w => w.1≤31).card ≤ 30285*c+300000 := by
  let D := (labels c).filter fun w => w.1≤31
  let I := Finset.Icc 2 31
  have map : Set.MapsTo Prod.fst (↑D : Set (ℕ × ℕ)) (↑I : Set ℕ) := by
    intro w hw
    obtain ⟨h,u⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1).1,u⟩
  have est (k) (hk : k∈I) :
      20000*(D.filter fun w => w.1=k).card ≤ ((9999+k)/k)*c+10000 := by
    have kp : 0<k := by have := Finset.mem_Icc.mp hk;omega
    have inc : (D.filter fun w => w.1=k) ⊆ ({k} : Finset ℕ) ×ˢ (Finset.Icc 1 ((c/k+1)/2)) := by
      rintro ⟨j,r⟩ hw
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hw
      change j=k at eq
      subst j
      obtain ⟨box,cap⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp mem).1
      have a : 2*r-1≤c/k := (Nat.le_div_iff_mul_le kp).mpr (by rw [Nat.mul_comm]; exact cap)
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp box).2).1,by omega⟩⟩
    have h := Finset.card_le_card inc
    rw [Finset.card_product,Finset.card_singleton,Nat.card_Icc] at h
    have := rounded c k kp
    omega
  have b := Finset.sum_le_sum est
  rw [←Finset.mul_sum,←Finset.card_eq_sum_card_fiberwise map,Finset.sum_add_distrib,
    ←Finset.sum_mul,Finset.sum_const,smul_eq_mul] at b
  rw [show (∑ k∈I,(9999+k)/k)=30285 by decide +kernel,show I.card=30 by decide] at b
  exact b

private theorem columns {c : ℕ} (limit : c≤680) :
    10000*((labels c).filter fun w => ¬w.1≤31).card ≤ 16810*c := by
  let D := (labels c).filter fun w => ¬w.1≤31
  let I := Finset.Icc 1 11
  have map : Set.MapsTo Prod.snd (↑D : Set (ℕ × ℕ)) (↑I : Set ℕ) := by
    rintro ⟨k,r⟩ hw
    obtain ⟨mem,no⟩ := Finset.mem_filter.mp hw
    obtain ⟨box,cap⟩ := Finset.mem_filter.mp mem
    have a : 32*(2*r-1)≤c := (Nat.mul_le_mul_right _ (show 32≤k by change ¬k≤31 at no;omega)).trans cap
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_product.mp box).2).1,by change r≤11;omega⟩
  have est (r) (hr : r∈I) :
      10000*(D.filter fun w => w.2=r).card ≤ ((9999+(2*r-1))/(2*r-1)-455)*c := by
    have pos : 0<2*r-1 := by have := Finset.mem_Icc.mp hr;omega
    have inc : (D.filter fun w => w.2=r) ⊆ (Finset.Icc 32 (c/(2*r-1))) ×ˢ ({r} : Finset ℕ) := by
      rintro ⟨k,j⟩ hw
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hw
      change j=r at eq
      subst j
      obtain ⟨h,u⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by change ¬k≤31 at u;omega,
        (Nat.le_div_iff_mul_le pos).mpr (Finset.mem_filter.mp h).2⟩,Finset.mem_singleton_self _⟩
    have h := Finset.card_le_card inc
    rw [Finset.card_product,Finset.card_singleton,Nat.card_Icc] at h
    have := rounded c (2*r-1) pos
    rw [Nat.sub_mul]
    omega
  have b := Finset.sum_le_sum est
  rw [←Finset.mul_sum,←Finset.card_eq_sum_card_fiberwise map,←Finset.sum_mul] at b
  rw [show (∑ r∈I,((9999+(2*r-1))/(2*r-1)-455))=16810 by decide +kernel] at b
  exact b

theorem label_count {c : ℕ} (limit : c≤680) : 100*(labels c).card ≤ 320*c+1500 := by
  have := rows c
  have := columns limit
  have := Finset.card_filter_add_card_filter_not (s:=labels c) (fun w => w.1≤31)
  omega

#print axioms label_count
end JSP233.TransferLeft
