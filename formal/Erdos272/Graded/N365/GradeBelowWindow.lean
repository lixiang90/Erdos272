module

public import Erdos272.Graded.N365.GradeBelowHigh
public import Erdos272.Graded.N365.GradeBelowFront
public import Erdos272.Graded.N365.GradeBelowLow

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion SparseSmall39
set_option autoImplicit false

def bottom (n : ℕ) := if n<354 then 8 else 9

/-- Only the exceptional cuts 24, 26, 27 and 30 survive above 22
from N = 310 on. From 363 on the last possible cut is 20. -/
def Remains (n m : ℕ) : Prop :=
  bottom n≤m ∧ m≤topSize n ∧
    (m≤20 ∨ m=21 ∧ n<363 ∨ m=22 ∧ n<326 ∨ m=23 ∧ n<308 ∨
     m=24 ∧ n<314 ∨ m=25 ∧ n<304 ∨ m=26 ∧ n<314 ∨ m=27 ∧ n<322 ∨ m=30 ∧ n<347)

variable {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

theorem restrict (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : First N F m c T) (left : start N≤m) (right : m≤topSize N) : Remains N m := by
  refine ⟨?_,right,?_⟩
  · by_contra! small
    unfold bottom at small
    unfold start at left
    have a : m=6 ∧ N≤309 ∨ m=7 ∧ N≤309 ∨ m=8 ∧ 354≤N ∧ N≤369 := by
      split_ifs at small left <;> omega
    rcases a with ⟨rfl,up⟩|⟨rfl,up⟩|⟨rfl,low,up⟩
    · exact cut6 lo up law bad (cut.sparse (by omega))
    · exact cut7 lo up law bad (cut.sparse (by omega))
    · exact cut8 low up law bad (cut.sparse (by omega))
  by_cases low : m≤20
  · exact .inl low
  have top : m≤30 := by unfold topSize at right; split_ifs at right <;> omega
  have bot : 21≤m := by omega
  interval_cases m
  · have h : N<363 := lt_of_not_ge fun h => high21 h hi law bad cut le_rfl le_rfl
    omega
  · have h : N<326 := lt_of_not_ge fun h => high22 h hi law bad cut le_rfl le_rfl
    omega
  · have h : N<308 := lt_of_not_ge fun h => high23 h hi law bad cut le_rfl le_rfl
    omega
  · have h : N<314 := lt_of_not_ge fun h => high24 h hi law bad cut le_rfl le_rfl
    omega
  · have h : N<304 := lt_of_not_ge fun h => high25 h hi law bad cut le_rfl le_rfl
    omega
  · have h : N<314 := lt_of_not_ge fun h => high26 h hi law bad cut le_rfl le_rfl
    omega
  · have h : N<322 := lt_of_not_ge fun h => high27 h hi law bad cut le_rfl (by dsimp only; split <;> decide)
    omega
  · have start : 339≤N := by unfold topSize at right; split_ifs at right <;> omega
    exact False.elim (high27 (by omega) hi law bad cut (by decide)
      (by simp [show ¬ N<339 by omega]))
  · have start : 339≤N := by unfold topSize at right; split_ifs at right <;> omega
    exact False.elim (high29 start hi law bad cut le_rfl le_rfl)
  · have h : N<347 := lt_of_not_ge fun h => high30 h hi law bad cut le_rfl le_rfl
    omega

theorem window (lo : 290≤N) (hi : N≤399) (law : Legal (Ground N) F) (bad : B N<F.card) :
    (∃ c∈Ground N, Shared F c (topSize N) ∧
      (∀ S∈Avoiders F c, lower N≤S.card) ∧
      ∃ S∈Avoiders F c, 100*S.card<58*N) ∨
    ∃ m c T, Remains N m ∧ First N F m c T := by
  rcases alternatives lo hi law bad with root|⟨m,x,Q,left,right,cut⟩
  · exact .inl root
  exact .inr ⟨m,x,Q,restrict lo hi law bad cut left right,cut⟩

end JSP233.GradeBelow
