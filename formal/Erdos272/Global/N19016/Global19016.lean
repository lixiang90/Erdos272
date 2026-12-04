module

public import Erdos272.Global.N19016.CompressedResult
public import Erdos272.Arithmetic.N19016.EarlierSchedules

@[expose] public section
namespace JSP233.Compressed.Earlier
open StarCompletion FirstSparseCut20258 PopulationRanges20258
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private theorem middle (m : ℕ) (lo : 43≤m) (hi : m≤65) : Win m 19016 19042 := by
  interval_cases m
  · exact early43
  · exact early44
  · exact early45
  · exact early46
  · exact early47
  · exact early48
  · exact early49
  · exact early50
  · exact early51
  · exact early52
  · exact early53
  · exact early54
  · exact early55
  · exact early56
  · exact early57
  · exact early58
  · exact early59
  · exact early60
  · exact early61
  · exact early62
  · exact early63
  · exact early64
  · exact early65

private theorem bandA : FiniteCuts19227.Band 66 76 19016 19042 :=
  FiniteCuts19227.large (q:=.marked ⟨66,199,29,12000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bandB : FiniteCuts19227.Band 77 237 19016 19042 :=
  FiniteCuts19227.large (q:=.marked ⟨77,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bandC : FiniteCuts19227.Band 238 1586 19016 19042 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- The same affine charge covers another 27 grounds with the same tariff library. -/
theorem upper_bound {N : ℕ} {F : Finset (Finset ℤ)} (lo : 19016≤N)
    (legal : Legal (Ground N) F) : F.card≤B N := by
  by_cases higher : 19043≤N
  · exact Compressed.upper_bound higher legal
  apply from_large_cut (by omega) (by omega) legal
  intro m c T size cut
  by_cases mid : m≤65
  · exact middle m size mid lo (by omega) legal cut
  by_cases near : m≤76
  · exact bandA m (by omega) near lo (by omega) legal cut
  by_cases far : m≤237
  · exact bandB m (by omega) far lo (by omega) legal cut
  have sparse := cut.sparse
  exact bandC m (by omega) (by omega) lo (by omega) legal cut

theorem exact_value (N : ℕ) (h : 19016≤N) : ExtremalValue45.Value N=B N :=
  (ExtremalValue45.exact_value_iff_actual_upper N (by omega)).mpr (fun _ hf => upper_bound h hf)

theorem optimal_family (N : ℕ) (h : 19016≤N) : ∃ F : Finset (Finset ℤ),
    Legal (Ground N) F ∧ F.card=B N ∧ ∀ G, Legal (Ground N) G → G.card≤F.card := by
  obtain ⟨F,hF,card⟩ := Construction45.szabo_lower_construction N (by omega)
  exact ⟨F,hF,card,fun G hG => (upper_bound h hG).trans card.ge⟩

#print axioms upper_bound
#print axioms exact_value
#print axioms optimal_family
end JSP233.Compressed.Earlier
