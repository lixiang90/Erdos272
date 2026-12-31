module

public import Erdos272.Graded.N318.GradeBridgeBand
public import Erdos272.Graded.N318.GradeTrioHigh11
public import Erdos272.Graded.N318.GradeTrioLow11
public import Erdos272.Graded.N318.GradeTrioEnd11
public import Erdos272.Graded.N318.GradeThirdEnd11
public import Erdos272.Graded.N318.GradeThirdLimit

@[expose] public section
namespace JSP233.GradeTernRun
open StarCompletion GradeBelow FirstSparseCut20258 GradeTrioRun
set_option autoImplicit false

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem eleven (lo : 318≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (cut : Cut N F 11 c T) : False :=
  GradeTern.exclude (by decide) (GradeTier.split small11 early11) end11
    (GradeTern.ofTrio late12) lo hi law bad cut

def left (n m : ℕ) :=
  if n<310 then 8≤m ∧ m≤14 else if n<318 then 8≤m ∧ m≤13 else 12≤m ∧ m≤13

theorem reduce (lo : 290≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (rem : Remains N m) (sel : First N F m c T) : left N m := by
  have old := GradeBridgeRun.reduce lo hi law bad rem sel
  unfold GradeBridgeRun.left at old
  unfold left
  by_cases small : N<318
  · split_ifs at old ⊢ <;> omega
  rw [ite_eq_right (by omega : ¬N<310),ite_eq_right small] at old ⊢
  by_contra! no
  obtain rfl : m=11 := by omega
  exact eleven (by omega) hi law bad (sel.sparse (by omega))

end JSP233.GradeTernRun
