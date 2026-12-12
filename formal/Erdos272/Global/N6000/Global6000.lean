module

public import Erdos272.Global.N6500.Global6500
public import Erdos272.Retention.N6000.SlideCommon
public import Erdos272.Arithmetic.N6000.LowerSlide
public import Erdos272.Arithmetic.N6000.MiddleSlide
public import Erdos272.Arithmetic.N6000.CentralSlide
public import Erdos272.Arithmetic.N6000.UpperSlide
public import Erdos272.Arithmetic.N6000.OuterSlide
public import Erdos272.Arithmetic.N6000.OutsideSlide

@[expose] public section
namespace JSP233.SlideWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 6000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 6500 ≤ N
  · exact RowWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 23
  · exact tiny small lo (by omega) legal cut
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
  by_cases to33 : m ≤ 33
  · exact band33 m (by omega) to33 lo (by omega) legal cut
  by_cases to34 : m ≤ 34
  · exact band34 m (by omega) to34 lo (by omega) legal cut
  by_cases to36 : m ≤ 36
  · exact band35 m (by omega) to36 lo (by omega) legal cut
  by_cases to39 : m ≤ 39
  · exact band37 m (by omega) to39 lo (by omega) legal cut
  by_cases to44 : m ≤ 44
  · exact band40 m (by omega) to44 lo (by omega) legal cut
  by_cases to54 : m ≤ 54
  · exact band45 m (by omega) to54 lo (by omega) legal cut
  by_cases to67 : m ≤ 67
  · exact band55 m (by omega) to67 lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 6000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 6000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.SlideWindow
