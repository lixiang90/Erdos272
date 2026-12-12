module

public import Erdos272.Global.N15853.Global15853
public import Erdos272.Retention.N13906.FringeCommon
public import Erdos272.Arithmetic.N13906.LowBands
public import Erdos272.Arithmetic.N13906.MiddleBands
public import Erdos272.Arithmetic.N13906.HighBands
public import Erdos272.Arithmetic.N13906.UpperBands
public import Erdos272.Arithmetic.N13906.OutsideFringe

@[expose] public section
namespace JSP233.FringeWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 13906 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 15853 ≤ N
  · exact DenseWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 35
  · exact tiny small lo (by omega) legal cut
  by_cases to38 : m ≤ 38
  · exact band36 m (by omega) to38 lo (by omega) legal cut
  by_cases to41 : m ≤ 41
  · exact band39 m (by omega) to41 lo (by omega) legal cut
  by_cases to44 : m ≤ 44
  · exact band42 m (by omega) to44 lo (by omega) legal cut
  by_cases to46 : m ≤ 46
  · exact band45 m (by omega) to46 lo (by omega) legal cut
  by_cases to48 : m ≤ 48
  · exact band47 m (by omega) to48 lo (by omega) legal cut
  by_cases to50 : m ≤ 50
  · exact band49 m (by omega) to50 lo (by omega) legal cut
  by_cases to52 : m ≤ 52
  · exact band51 m (by omega) to52 lo (by omega) legal cut
  by_cases to54 : m ≤ 54
  · exact band53 m (by omega) to54 lo (by omega) legal cut
  by_cases to56 : m ≤ 56
  · exact band55 m (by omega) to56 lo (by omega) legal cut
  by_cases to58 : m ≤ 58
  · exact band57 m (by omega) to58 lo (by omega) legal cut
  by_cases to61 : m ≤ 61
  · exact band59 m (by omega) to61 lo (by omega) legal cut
  by_cases to65 : m ≤ 65
  · exact band62 m (by omega) to65 lo (by omega) legal cut
  by_cases to70 : m ≤ 70
  · exact band66 m (by omega) to70 lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 13906 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 13906 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.FringeWindow
