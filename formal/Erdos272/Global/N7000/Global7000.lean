module

public import Erdos272.Global.N7500.Global7500
public import Erdos272.Retention.N7000.TripleCommon
public import Erdos272.Arithmetic.N7000.LowerTriple
public import Erdos272.Arithmetic.N7000.MiddleTriple
public import Erdos272.Arithmetic.N7000.CentralTriple
public import Erdos272.Arithmetic.N7000.UpperTriple
public import Erdos272.Arithmetic.N7000.OuterTriple
public import Erdos272.Arithmetic.N7000.OutsideTriple

@[expose] public section
namespace JSP233.TripleWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 7000 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 7500 ≤ N
  · exact WeightWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 24
  · exact tiny small lo (by omega) legal cut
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
  by_cases to35 : m ≤ 35
  · exact band35 m (by omega) to35 lo (by omega) legal cut
  by_cases to36 : m ≤ 36
  · exact band36 m (by omega) to36 lo (by omega) legal cut
  by_cases to37 : m ≤ 37
  · exact band37 m (by omega) to37 lo (by omega) legal cut
  by_cases to38 : m ≤ 38
  · exact band38 m (by omega) to38 lo (by omega) legal cut
  by_cases to40 : m ≤ 40
  · exact band39 m (by omega) to40 lo (by omega) legal cut
  by_cases to42 : m ≤ 42
  · exact band41 m (by omega) to42 lo (by omega) legal cut
  by_cases to45 : m ≤ 45
  · exact band43 m (by omega) to45 lo (by omega) legal cut
  by_cases to49 : m ≤ 49
  · exact band46 m (by omega) to49 lo (by omega) legal cut
  by_cases to56 : m ≤ 56
  · exact band50 m (by omega) to56 lo (by omega) legal cut
  by_cases to67 : m ≤ 67
  · exact band57 m (by omega) to67 lo (by omega) legal cut
  by_cases last : m ≤ 237
  · exact bandB m (by omega) last lo (by omega) legal cut
  exact bandC lo (by omega) legal cut (by omega)

theorem exact_value (N : ℕ) (lo : 7000 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 7000 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.TripleWindow
