module

public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.StrideWindow
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258 PopulationBands20258
open IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

/-- Outside the root every crooked member has at least m points. The
affine bound prices the rooted remainder at its own minimum size. -/
theorem uniform {a b m x h : ℕ} (low : 4≤m) (up : m≤549)
    (floor : h≤UniformNumeric84364.value m)
    (cost : AffineWindow.Valid (block a b m m 0 0 x) 0 ((m-1)*m+1) m h 0) :
    Win m a b := by
  have two : 161≤a := cost.1
  have high : b<2^16 := cost.2.2.1
  apply complete (by omega) (by omega)
  intro N F c T lo hi legal cut many few
  apply AffineWindow.upper (z:=block a b m m 0 0 x) lo hi le_rfl le_rfl legal cut cost many few
  intro A sub large
  have each (S : Finset ℤ) (hs : S∈A) : h≤(Pool S).card :=
    UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (Finset.mem_filter.mp (sub hs)).1)
      (Finset.mem_filter.mp (sub hs)).2 low up (large S hs) floor
  simpa only [Finset.sum_const,smul_eq_mul,Nat.mul_comm h,Nat.add_zero] using Finset.sum_le_sum each

theorem cut41 : Win 41 18648 18729 :=
  uniform (x:=15560) (h:=488) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem cut42 : Win 42 18648 18729 :=
  uniform (x:=15420) (h:=500) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem tiny {m : ℕ} (sm : m≤40) : Win m 18648 18729 := by
  intro N F c T lo hi legal cut
  have hit := (actual_sparse_membership.mp cut.omitter).1
  apply FortyFourFamily20258.of_member (by omega) (by omega : m+1≤N) legal hit cut.crooked
  rw [cut.size]
  have bound := Nat.mul_le_mul (show m-1≤39 by omega) sm
  omega

theorem bandA : FiniteCuts19227.Band 66 76 18648 18729 :=
  FiniteCuts19227.large (q:=.marked ⟨66,199,29,12000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bandB : FiniteCuts19227.Band 77 237 18648 18729 :=
  FiniteCuts19227.large (q:=.marked ⟨77,223,30,15000⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem bandC : FiniteCuts19227.Band 238 1560 18648 18729 :=
  FiniteCuts19227.large (q:=.uniform 238) (pc:=80)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end JSP233.StrideWindow
