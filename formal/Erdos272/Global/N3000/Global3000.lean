module

public import Erdos272.Global.N3400.Global3400
public import Erdos272.Retention.N3000.LatticeCommon
public import Erdos272.Arithmetic.N3000.LowLattice
public import Erdos272.Arithmetic.N3000.NearLattice
public import Erdos272.Arithmetic.N3000.LongLattice
public import Erdos272.Arithmetic.N3000.OutsideLattice

@[expose] public section
namespace JSP233.LatticeWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 3000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 3400 ≤ N
  · exact CoverWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 16
  · exact tiny small lo (by omega) legal cut
  by_cases to20 : m ≤ 20
  · exact band17 m (by omega) to20 lo (by omega) legal cut
  by_cases to24 : m ≤ 24
  · exact band21 m (by omega) to24 lo (by omega) legal cut
  by_cases to28 : m ≤ 28
  · exact band25 m (by omega) to28 lo (by omega) legal cut
  by_cases to32 : m ≤ 32
  · exact band29 m (by omega) to32 lo (by omega) legal cut
  by_cases to36 : m ≤ 36
  · exact band33 m (by omega) to36 lo (by omega) legal cut
  by_cases to42 : m ≤ 42
  · exact band37 m (by omega) to42 lo (by omega) legal cut
  by_cases to52 : m ≤ 52
  · exact band43 m (by omega) to52 lo (by omega) legal cut
  by_cases to113 : m ≤ 113
  · exact band53 m (by omega) to113 lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 3000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 3000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.LatticeWindow
