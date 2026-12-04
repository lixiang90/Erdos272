module

public import Erdos272.Arithmetic.N18979.Cuts43
public import Erdos272.Arithmetic.N18979.Cuts48
public import Erdos272.Arithmetic.N18979.Cuts51
public import Erdos272.Arithmetic.N18979.Cuts56
public import Erdos272.Global.N19016.CompressedResult

@[expose] public section
namespace JSP233.ClusterResult
open StarCompletion FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private theorem middle (m : ℕ) (lo : 43≤m) (hi : m≤65) : Win m 18979 19042 := by
  interval_cases m
  exacts [cut43,cut44,cut45,cut46,cut47,cut48,cut49,cut50,cut51,cut52,cut53,cut54,
    cut55,cut56,cut57,cut58,cut59,cut60,cut61,cut62,cut63,cut64,cut65]

private theorem bandA : FiniteCuts19227.Band 66 76 18979 19042 :=
  FiniteCuts19227.large (q:=.marked ⟨66,199,29,12000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bandB : FiniteCuts19227.Band 77 237 18979 19042 :=
  FiniteCuts19227.large (q:=.marked ⟨77,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bandC : FiniteCuts19227.Band 238 1586 18979 19042 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- Every legal family on the original ground satisfies the conjectured upper bound. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18979≤N)
    (legal : Legal (Ground N) F) : F.card≤B N := by
  by_cases higher : 19043≤N
  · exact Compressed.upper_bound higher legal
  apply Compressed.from_large_cut (by omega) (by omega) legal
  intro m c T size cut
  by_cases mid : m≤65
  · exact middle m size mid lo (by omega) legal cut
  by_cases near : m≤76
  · exact bandA m (by omega) near lo (by omega) legal cut
  by_cases far : m≤237
  · exact bandB m (by omega) far lo (by omega) legal cut
  have sparse := cut.sparse
  exact bandC m (by omega) (by omega) lo (by omega) legal cut

theorem exact_value (N : ℕ) (lo : 18979≤N) : ExtremalValue45.Value N=B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ hf => upper_bound lo hf)

theorem optimal_family (N : ℕ) (lo : 18979≤N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,hF,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,hF,card,fun G hG => (upper_bound lo hG).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.ClusterResult
