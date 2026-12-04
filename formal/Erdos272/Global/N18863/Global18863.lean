module

public import Erdos272.Arithmetic.N18863.LowerCutRows
public import Erdos272.Arithmetic.N18863.CutRows49
public import Erdos272.Arithmetic.N18863.CutRows50
public import Erdos272.Arithmetic.N18863.CenterCutRows
public import Erdos272.Arithmetic.N18863.CutRows53
public import Erdos272.Arithmetic.N18863.UpperCutRows
public import Erdos272.Arithmetic.N18863.LargeOverlapCuts
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.OverlapResult
open StarCompletion FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false

private theorem middle {m : ℕ} (lo : 43≤m) (hi : m≤65) : Win m 18863 19042 := by
  interval_cases m
  exacts [cut43,cut44,cut45,cut46,cut47,cut48,cut49,cut50,cut51,cut52,cut53,cut54,
    cut55,cut56,cut57,cut58,cut59,cut60,cut61,cut62,cut63,cut64,cut65]

/-- The upper bound for families on the original integer ground. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18863≤N)
    (legal : Legal (Ground N) F) : F.card≤B N := by
  by_cases high : 19043≤N
  · exact Compressed.upper_bound high legal
  apply Compressed.from_large_cut lo (by omega) legal
  intro m c T minSize cut
  by_cases small : m≤65
  · exact middle minSize small lo (by omega) legal cut
  by_cases medium : m≤76
  · exact bandA m (by omega) medium lo (by omega) legal cut
  by_cases large : m≤237
  · exact bandB m (by omega) large lo (by omega) legal cut
  have sparse := cut.sparse
  exact bandC m (by omega) (by omega) lo (by omega) legal cut

theorem exact_value (N : ℕ) (lo : 18863≤N) : ExtremalValue45.Value N=B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ h => upper_bound lo h)

theorem optimal_family (N : ℕ) (lo : 18863≤N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,h,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,h,card,fun G hG => (upper_bound lo hG).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.OverlapResult
