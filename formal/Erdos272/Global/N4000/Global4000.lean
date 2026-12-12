module

public import Erdos272.Global.N4500.Global4500
public import Erdos272.Retention.N4000.IntervalCommon
public import Erdos272.Arithmetic.N4000.LowInterval
public import Erdos272.Arithmetic.N4000.ShortInterval
public import Erdos272.Arithmetic.N4000.NearInterval
public import Erdos272.Arithmetic.N4000.HighInterval
public import Erdos272.Arithmetic.N4000.LongInterval
public import Erdos272.Arithmetic.N4000.OutsideInterval

@[expose] public section
namespace JSP233.IntervalWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 4000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 4500 ≤ N
  · exact PrimitiveWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 18
  · exact tiny small lo (by omega) legal cut
  by_cases to20 : m ≤ 20
  · exact band19 m (by omega) to20 lo (by omega) legal cut
  by_cases to21 : m ≤ 21
  · exact band21 m (by omega) to21 lo (by omega) legal cut
  by_cases to22 : m ≤ 22
  · exact band22 m (by omega) to22 lo (by omega) legal cut
  by_cases to23 : m ≤ 23
  · exact band23 m (by omega) to23 lo (by omega) legal cut
  by_cases to24 : m ≤ 24
  · exact band24 m (by omega) to24 lo (by omega) legal cut
  by_cases to25 : m ≤ 25
  · exact band25 m (by omega) to25 lo (by omega) legal cut
  by_cases to26 : m ≤ 26
  · exact band26 m (by omega) to26 lo (by omega) legal cut
  by_cases to27 : m ≤ 27
  · exact band27 m (by omega) to27 lo (by omega) legal cut
  by_cases to28 : m ≤ 28
  · exact band28 m (by omega) to28 lo (by omega) legal cut
  by_cases to29 : m ≤ 29
  · exact band29 m (by omega) to29 lo (by omega) legal cut
  by_cases to31 : m ≤ 31
  · exact band30 m (by omega) to31 lo (by omega) legal cut
  by_cases to33 : m ≤ 33
  · exact band32 m (by omega) to33 lo (by omega) legal cut
  by_cases to36 : m ≤ 36
  · exact band34 m (by omega) to36 lo (by omega) legal cut
  by_cases to41 : m ≤ 41
  · exact band37 m (by omega) to41 lo (by omega) legal cut
  by_cases to49 : m ≤ 49
  · exact band42 m (by omega) to49 lo (by omega) legal cut
  by_cases to113 : m ≤ 113
  · exact band50 m (by omega) to113 lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 4000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 4000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.IntervalWindow
