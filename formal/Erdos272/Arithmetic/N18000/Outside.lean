module

public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.AnchorWindow
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258 PopulationBands20258
open IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem tiny {m : ℕ} (sm : m≤40) : Win m 18000 18647 := by
  intro N F c T lo hi legal cut
  have hit := (actual_sparse_membership.mp cut.omitter).1
  apply FortyFourFamily20258.of_member (by omega) (by omega : m+1≤N) legal hit cut.crooked
  rw [cut.size]
  have bound := Nat.mul_le_mul (show m-1≤39 by omega) sm
  omega

theorem bandB : FiniteCuts19227.Band 77 237 18000 18647 :=
  FiniteCuts19227.large (q:=.marked ⟨77,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bandC {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (low : 18000≤N) (high : N≤18647) (legal : Legal (Ground N) F)
    (cut : FirstSparseCut20258.Cut N F m c T) (big : 238≤m) : F.card≤B N := by
  have sparse := cut.sparse
  by_cases early : N≤18323
  · have one : FiniteCuts19227.Band 238 1526 18000 18323 :=
      FiniteCuts19227.large (q:=.uniform 238) (pc:=82)
        (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact one m big (by omega) low early legal cut
  have two : FiniteCuts19227.Band 238 1553 18324 18647 :=
    FiniteCuts19227.large (q:=.uniform 238) (pc:=82)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact two m big (by omega) (by omega) high legal cut

end JSP233.AnchorWindow
