module

public import Erdos272.Counting.N19227.FiniteCuts19227
public import Erdos272.Arithmetic.N20258.LargeCuts.From76
public import Erdos272.Arithmetic.N20258.LargeCuts.From78
public import Erdos272.Arithmetic.N20258.LargeCuts.From81
public import Erdos272.Arithmetic.N20258.LargeCuts.From85
public import Erdos272.Arithmetic.N20258.LargeCuts.From91
public import Erdos272.Arithmetic.N20258.LargeCuts.From111
public import Erdos272.Arithmetic.N20258.LargeCuts.From450

@[expose] public section
namespace JSP233.Compressed.HighCuts
open StarCompletion FirstSparseCut20258 PopulationRanges20258
open ConcentratedBands20258 LargeCuts20258 EndpointCover20258
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private theorem bandA : FiniteCuts19227.Band 76 76 19043 20257 :=
  FiniteCuts19227.large (q:=.marked ⟨76,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem bandB : FiniteCuts19227.Band 77 237 19043 20257 :=
  FiniteCuts19227.large (q:=.marked ⟨77,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem uniform₁ : FiniteCuts19227.Band 238 1616 19043 19403 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=81) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
private theorem uniform₂ : FiniteCuts19227.Band 238 1647 19404 19774 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=82) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
private theorem uniform₃ : FiniteCuts19227.Band 238 1679 19775 20150 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=82) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
private theorem uniform₄ : FiniteCuts19227.Band 238 1688 20151 20257 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=74) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private def bands := [band76,band78,band81,band85,band91,band111,band450]

private theorem valid (b : Band) (hb : b∈bands) :
    b.Layout 20258 39999 ∧ ∀ r∈b.runs,r.Valid b.lower b.upper := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact band76_valid | exact band78_valid | exact band81_valid |
    exact band85_valid | exact band91_valid | exact band111_valid | exact band450_valid

theorem upper {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 19043≤N) (hi : N≤39999) (size : 76≤m) (legal : Legal (Ground N) F) (cut : Cut N F m c T) :
    F.card≤B N := by
  have sparse := cut.sparse
  by_cases d : N≤20257
  · by_cases s : m≤76
    · exact bandA m size s lo d legal cut
    by_cases t : m≤237
    · exact bandB m (by omega) t lo d legal cut
    by_cases a : N≤19403
    · exact uniform₁ m (by omega) (by omega) lo a legal cut
    by_cases b : N≤19774
    · exact uniform₂ m (by omega) (by omega) (by omega) b legal cut
    by_cases e : N≤20150
    · exact uniform₃ m (by omega) (by omega) (by omega) e legal cut
    exact uniform₄ m (by omega) (by omega) (by omega) d legal cut
  have asc : increasing 76 3400 (bands.map Band.upper)=true := by decide +kernel
  obtain ⟨p,hp,l,u,_⟩ := locate _ asc size (by omega)
  have matchBand : ∀ p∈rows 76 (bands.map Band.upper),∃ b∈bands,b.lower=p.1 ∧ b.upper=p.2 := by decide +kernel
  obtain ⟨z,hz,left,right⟩ := matchBand p hp
  exact ConcentratedBands20258.upper (b:=z) (by omega) hi (left.symm ▸ l) (right.symm ▸ u)
    legal cut (valid z hz).1 (valid z hz).2 (by omega)

end JSP233.Compressed.HighCuts
