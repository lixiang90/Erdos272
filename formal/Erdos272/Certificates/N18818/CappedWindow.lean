module

public import Erdos272.Certificates.N18863.OverlapWindow
public import Erdos272.Global.N20258.CutoffFamily20258

@[expose] public section
namespace JSP233.CappedWindow
open StarCompletion PrivatePairExistence FirstSparseCut20258 Density41
open ClusterWindow PopulationRanges20258 OverlapWindow
open scoped Classical
set_option autoImplicit false

/-- Ordered first hits for the real 49-point crooked anchor save five population units. -/
theorem cap49_of_room {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 1000 ≤ N) (hi : N ≤ 19042) (legal : Legal (Ground N) F) (cut : Cut N F 49 c T) :
    (CrookedMembers F).card ≤ 2348*(N-2) := by
  obtain ⟨mem,bad,_⟩ := actual_sparse_membership.mp cut.omitter
  have bound := CutoffFamily20258.fixed_cap (m:=49) (a:=49) legal (by decide) le_rfl
    (by omega) (by omega) ⟨T, Finset.mem_filter.mpr ⟨mem,bad⟩,cut.size.le⟩ cut.crooked
  norm_num [CutoffFamily20258.fixedCap,FixedSmallScalars82427.Coefficient,
    FixedSmallScalars82427.Credit,Nat.choose_two_right] at bound
  have credit : ((CrookedMembers F).card : ℝ)+116474 ≤ 2353*(N : ℝ) := by linarith only [bound]
  have asNat : (CrookedMembers F).card+116474 ≤ 2353*N := by exact_mod_cast credit
  omega

theorem cap49 {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : 18818 ≤ N) (hi : N ≤ 19042) (legal : Legal (Ground N) F) (cut : Cut N F 49 c T) :
    (CrookedMembers F).card ≤ 2348*(N-2) :=
  cap49_of_room (by omega) hi legal cut

/-- The last population row may stop at the geometric cap, even when the coarse cap is larger. -/
private theorem strip49_of_room {a b : ℕ} (left : 1000 ≤ a) (right : b ≤ 19042) (rs : List Row)
    (same : steps (fun l r => decide (shared 49 l r)) (fun _ => true) 0 rs = true)
    (cost : steps (fun l r => decide (price 49 a b l r)) (fun l => decide (l=2348)) 0 rs = true) :
    Win 49 a b := by
  intro N F c T lo hi legal cut
  obtain ⟨mem,bad,_⟩ := actual_sparse_membership.mp cut.omitter
  have pos := Finset.card_pos.mpr (show (CrookedMembers F).Nonempty from ⟨T,Finset.mem_filter.mpr ⟨mem,bad⟩⟩)
  exact ClusterWindow.covered_segment (by omega) rs 0 (OverlapWindow.covered_of_steps rs 0 same cost)
    lo hi legal cut (by simpa using pos)
    (cap49_of_room (left.trans lo) (hi.trans right) legal cut)

theorem strip49 {a b : ℕ} (left : 18818 ≤ a) (right : b ≤ 19042) (rs : List Row)
    (same : steps (fun l r => decide (shared 49 l r)) (fun _ => true) 0 rs = true)
    (cost : steps (fun l r => decide (price 49 a b l r)) (fun l => decide (l=2348)) 0 rs = true) :
    Win 49 a b :=
  strip49_of_room (by omega) right rs same cost

def checks49From (base : ℕ) (rs : List Row) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (b < a)
  | a, h::hs => decide (base ≤ a ∧ h ≤ 19042) &&
      steps (fun l r => decide (price 49 a h l r)) (fun l => decide (l=2348)) 0 rs && checks49From base rs b (h+1) hs

abbrev checks49 (rs : List Row) (b : ℕ) := checks49From 18818 rs b

theorem chain49From {base a b : ℕ} (space : 1000 ≤ base) (rs : List Row) (hs : List ℕ)
    (same : steps (fun l r => decide (shared 49 l r)) (fun _ => true) 0 rs = true)
    (ok : checks49From base rs b a hs = true) : Win 49 a b := by
  induction hs generalizing a with
  | nil =>
    have empty : b < a := of_decide_eq_true ok
    intro N F c T lo hi; omega
  | cons h hs ih =>
    simp only [checks49From,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact join_ground (strip49_of_room (space.trans ok.1.1.1) ok.1.1.2 rs same ok.1.2) (ih ok.2)

theorem chain49 {a b : ℕ} (rs : List Row) (hs : List ℕ)
    (same : steps (fun l r => decide (shared 49 l r)) (fun _ => true) 0 rs = true)
    (ok : checks49 rs b a hs = true) : Win 49 a b :=
  chain49From (base:=18818) (by decide) rs hs same ok

end JSP233.CappedWindow
