module

public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.Width1360Window
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258 PopulationBands20258
open IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 7300000

theorem tiny {m : ℕ} (sm : m≤10) : Win m 1360 1419 := by
  intro N F c T lo hi legal cut
  have hit := (actual_sparse_membership.mp cut.omitter).1
  apply FortyFourFamily20258.of_member (by omega) (by omega : m+1≤N) legal hit cut.crooked
  rw [cut.size]
  have bound := Nat.mul_le_mul (show m-1≤9 by omega) sm
  omega

end JSP233.Width1360Window
