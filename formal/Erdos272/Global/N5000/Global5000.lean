module

public import Erdos272.Global.N5600.Global5600
public import Erdos272.Retention.N5000.EdgeCommon
public import Erdos272.Arithmetic.N5000.LowerEdge
public import Erdos272.Arithmetic.N5000.MiddleEdge
public import Erdos272.Arithmetic.N5000.CentralEdge
public import Erdos272.Arithmetic.N5000.UpperEdge
public import Erdos272.Arithmetic.N5000.OuterEdge
public import Erdos272.Arithmetic.N5000.OutsideEdge

@[expose] public section
namespace JSP233.EdgeWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 5000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 5600 ≤ N
  · exact GridWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 21
  · exact tiny small lo (by omega) legal cut
  by_cases to23 : m ≤ 23
  · exact band22 m (by omega) to23 lo (by omega) legal cut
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
  by_cases to30 : m ≤ 30
  · exact band30 m (by omega) to30 lo (by omega) legal cut
  by_cases to31 : m ≤ 31
  · exact band31 m (by omega) to31 lo (by omega) legal cut
  by_cases to32 : m ≤ 32
  · exact band32 m (by omega) to32 lo (by omega) legal cut
  by_cases to34 : m ≤ 34
  · exact band33 m (by omega) to34 lo (by omega) legal cut
  by_cases to37 : m ≤ 37
  · exact band35 m (by omega) to37 lo (by omega) legal cut
  by_cases to41 : m ≤ 41
  · exact band38 m (by omega) to41 lo (by omega) legal cut
  by_cases to48 : m ≤ 48
  · exact band42 m (by omega) to48 lo (by omega) legal cut
  by_cases to67 : m ≤ 67
  · exact band49 m (by omega) to67 lo (by omega) legal cut
  by_cases last : m ≤ 140
  · exact band68 m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 5000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 5000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.EdgeWindow
