module

public import Erdos272.Global.N3000.Global3000
public import Erdos272.Retention.N2600.FrontierCommon
public import Erdos272.Arithmetic.N2600.LowFrontier
public import Erdos272.Arithmetic.N2600.NearFrontier
public import Erdos272.Arithmetic.N2600.LongFrontier
public import Erdos272.Arithmetic.N2600.OutsideFrontier

@[expose] public section
namespace JSP233.FrontierWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 2600 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 3000 ≤ N
  · exact LatticeWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 15
  · exact tiny small lo (by omega) legal cut
  by_cases to19 : m ≤ 19
  · exact band16 m (by omega) to19 lo (by omega) legal cut
  by_cases to22 : m ≤ 22
  · exact band20 m (by omega) to22 lo (by omega) legal cut
  by_cases to25 : m ≤ 25
  · exact band23 m (by omega) to25 lo (by omega) legal cut
  by_cases to28 : m ≤ 28
  · exact band26 m (by omega) to28 lo (by omega) legal cut
  by_cases to31 : m ≤ 31
  · exact band29 m (by omega) to31 lo (by omega) legal cut
  by_cases to34 : m ≤ 34
  · exact band32 m (by omega) to34 lo (by omega) legal cut
  by_cases to38 : m ≤ 38
  · exact band35 m (by omega) to38 lo (by omega) legal cut
  by_cases to43 : m ≤ 43
  · exact band39 m (by omega) to43 lo (by omega) legal cut
  by_cases to113 : m ≤ 113
  · exact band44 m (by omega) to113 lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 2600 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 2600 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.FrontierWindow
