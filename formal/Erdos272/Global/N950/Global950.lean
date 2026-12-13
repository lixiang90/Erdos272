module

public import Erdos272.Global.N1000.Global1000
public import Erdos272.Retention.N950.MarginCommon
public import Erdos272.Counting.N950.MarginLong
public import Erdos272.Arithmetic.N950.CoreMargin
public import Erdos272.Arithmetic.N950.EdgeMargin
public import Erdos272.Arithmetic.N950.ElevenMargin
public import Erdos272.Arithmetic.N950.FirstMargin
public import Erdos272.Arithmetic.N950.FourteenMargin
public import Erdos272.Arithmetic.N950.LastMargin
public import Erdos272.Arithmetic.N950.LateMargin
public import Erdos272.Arithmetic.N950.LaterMargin
public import Erdos272.Arithmetic.N950.LongMargin
public import Erdos272.Arithmetic.N950.MiddleMargin
public import Erdos272.Arithmetic.N950.MidMargin
public import Erdos272.Arithmetic.N950.NearMargin
public import Erdos272.Arithmetic.N950.OpenMargin
public import Erdos272.Arithmetic.N950.PairMargin
public import Erdos272.Arithmetic.N950.PlusMargin
public import Erdos272.Arithmetic.N950.QuarterMargin
public import Erdos272.Arithmetic.N950.SmallMargin
public import Erdos272.Arithmetic.N950.TenMargin
public import Erdos272.Arithmetic.N950.ThirteenMargin
public import Erdos272.Arithmetic.N950.TwelveMargin

@[expose] public section
namespace JSP233.MarginWindow
open StarCompletion DenseDeletion40 FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

/-- The common-root recovery and all first empty-kernel cuts on the original ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 950 ≤ N)
    (legal : Legal (Ground N) F) : F.card ≤ B N := by
  by_cases known : 1000 ≤ N
  · exact VisibleWindow.upper_bound known legal
  by_cases commonRoot : ∃ c ∈ Ground N, ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S
  · exact common_upper lo (by omega) legal commonRoot
  by_contra! counter
  obtain ⟨m,c,T,cut⟩ := FiniteCuts19227.first (by omega) legal counter commonRoot
  apply (not_le_of_gt counter)
  by_cases small : m ≤ 9
  · exact ends (.inl small) lo (by omega) legal cut
  by_cases to10 : m ≤ 10
  · exact band10 m (by omega) to10 lo (by omega) legal cut
  by_cases to11 : m ≤ 11
  · exact band11 m (by omega) to11 lo (by omega) legal cut
  by_cases to12 : m ≤ 12
  · exact band12 m (by omega) to12 lo (by omega) legal cut
  by_cases to13 : m ≤ 13
  · exact band13 m (by omega) to13 lo (by omega) legal cut
  by_cases to14 : m ≤ 14
  · exact band14 m (by omega) to14 lo (by omega) legal cut
  by_cases to15 : m ≤ 15
  · exact band15 m (by omega) to15 lo (by omega) legal cut
  by_cases to16 : m ≤ 16
  · exact band16 m (by omega) to16 lo (by omega) legal cut
  by_cases to17 : m ≤ 17
  · exact band17 m (by omega) to17 lo (by omega) legal cut
  by_cases to18 : m ≤ 18
  · exact band18 m (by omega) to18 lo (by omega) legal cut
  by_cases to19 : m ≤ 19
  · exact band19 m (by omega) to19 lo (by omega) legal cut
  by_cases to20 : m ≤ 20
  · exact band20 m (by omega) to20 lo (by omega) legal cut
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
  by_cases to32 : m ≤ 32
  · exact band30 m (by omega) to32 lo (by omega) legal cut
  by_cases to36 : m ≤ 36
  · exact band33 m (by omega) to36 lo (by omega) legal cut
  by_cases to41 : m ≤ 41
  · exact band37 m (by omega) to41 lo (by omega) legal cut
  by_cases to50 : m ≤ 50
  · exact band42 m (by omega) to50 lo (by omega) legal cut
  by_cases to59 : m ≤ 59
  · exact band51 m (by omega) to59 lo (by omega) legal cut
  exact ends (.inr (by omega)) lo (by omega) legal cut

theorem exact_value (N : ℕ) (lo : 950 ≤ N) : ExtremalValue45.Value N = B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ legal => upper_bound lo legal)

theorem optimal_family (N : ℕ) (lo : 950 ≤ N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,legal,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,legal,card,fun G h => (upper_bound lo h).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.MarginWindow
