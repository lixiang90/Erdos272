module

public import Erdos272.Arithmetic.N5600.GridCap40
public import Erdos272.Arithmetic.N5600.GridCap50
public import Erdos272.Arithmetic.N5600.GridCap60

@[expose] public section
namespace JSP233.GridWindow
open StarCompletion WeightWindow
set_option autoImplicit false

def width (a : ℕ) :=
  if a=30 then 325 else
  if a=35 then 388 else
  if a=40 then 470 else
  if a=45 then 542 else
  if a=50 then 606 else
  if a=55 then 650 else
  if a=60 then 712 else
  if a=65 then 778 else 6000

theorem region_cost {x y : ℤ} {N : ℕ} (xy : x<y)
    (gap : (y-x).toNat<N) (cap : N≤6000) (a : ℕ) :
    (Ground N ∩ region x y a).card ≤ width a := by
  unfold width
  split
  · subst a; exact certified xy gap cap cost30
  split
  · subst a; exact certified xy gap cap cost35
  split
  · subst a; exact certified xy gap cap cost40
  split
  · subst a; exact certified xy gap cap cost45
  split
  · subst a; exact certified xy gap cap cost50
  split
  · subst a; exact certified xy gap cap cost55
  split
  · subst a; exact certified xy gap cap cost60
  split
  · subst a; exact certified xy gap cap cost65
  exact (Finset.card_le_card Finset.inter_subset_left).trans ((ground_card N).le.trans cap)

#print axioms region_cost
end JSP233.GridWindow
