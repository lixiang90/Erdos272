module

public import Erdos272.Global.N18000.Global18000
public import Erdos272.Retention.N15853.DenseCommon
public import Erdos272.Arithmetic.N15853.FirstBands
public import Erdos272.Arithmetic.N15853.LaterBands
public import Erdos272.Arithmetic.N15853.OutsideDense

@[expose] public section
namespace JSP233.DenseWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 15853 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 18000 ≤ N
  · exact AnchorWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 37
  · exact tiny small lo (by omega) legal cut
  by_cases to41 : m ≤ 41
  · exact band38 m (by omega) to41 lo (by omega) legal cut
  by_cases to45 : m ≤ 45
  · exact band42 m (by omega) to45 lo (by omega) legal cut
  by_cases to49 : m ≤ 49
  · exact band46 m (by omega) to49 lo (by omega) legal cut
  by_cases to53 : m ≤ 53
  · exact band50 m (by omega) to53 lo (by omega) legal cut
  by_cases to56 : m ≤ 56
  · exact band54 m (by omega) to56 lo (by omega) legal cut
  by_cases to59 : m ≤ 59
  · exact band57 m (by omega) to59 lo (by omega) legal cut
  by_cases to62 : m ≤ 62
  · exact band60 m (by omega) to62 lo (by omega) legal cut
  by_cases to66 : m ≤ 66
  · exact band63 m (by omega) to66 lo (by omega) legal cut
  by_cases to71 : m ≤ 71
  · exact band67 m (by omega) to71 lo (by omega) legal cut
  by_cases to76 : m ≤ 76
  · exact band72 m (by omega) to76 lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 15853 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 15853 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.DenseWindow
