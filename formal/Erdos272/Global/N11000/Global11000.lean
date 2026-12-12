module

public import Erdos272.Global.N12000.Global12000
public import Erdos272.Retention.N11000.SourceCommon
public import Erdos272.Arithmetic.N11000.StartCuts
public import Erdos272.Arithmetic.N11000.EndCuts
public import Erdos272.Arithmetic.N11000.OutsideSources

@[expose] public section
namespace JSP233.SourceWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 11000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 12000 ≤ N
  · exact PowerWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 31
  · exact tiny small lo (by omega) legal cut
  by_cases to34 : m ≤ 34
  · exact band32 m (by omega) to34 lo (by omega) legal cut
  by_cases to36 : m ≤ 36
  · exact band35 m (by omega) to36 lo (by omega) legal cut
  by_cases to38 : m ≤ 38
  · exact band37 m (by omega) to38 lo (by omega) legal cut
  by_cases to40 : m ≤ 40
  · exact band39 m (by omega) to40 lo (by omega) legal cut
  by_cases to42 : m ≤ 42
  · exact band41 m (by omega) to42 lo (by omega) legal cut
  by_cases to44 : m ≤ 44
  · exact band43 m (by omega) to44 lo (by omega) legal cut
  by_cases to47 : m ≤ 47
  · exact band45 m (by omega) to47 lo (by omega) legal cut
  by_cases to50 : m ≤ 50
  · exact band48 m (by omega) to50 lo (by omega) legal cut
  by_cases to54 : m ≤ 54
  · exact band51 m (by omega) to54 lo (by omega) legal cut
  by_cases to60 : m ≤ 60
  · exact band55 m (by omega) to60 lo (by omega) legal cut
  by_cases to67 : m ≤ 67
  · exact band61 m (by omega) to67 lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 11000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 11000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.SourceWindow
