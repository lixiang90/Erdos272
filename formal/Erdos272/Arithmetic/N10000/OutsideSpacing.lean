module

public import Erdos272.Counting.N19016.AffineWindow
public import Erdos272.Counting.N19227.FiniteCuts19227

@[expose] public section
namespace JSP233.SpacingWindow
open StarCompletion PrivatePairExistence Density41 PopulationRanges20258 PopulationBands20258
open IntrinsicTriples208
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem tiny {m : ℕ} (sm : m≤29) : Win m 10000 10999 := by
  intro N F c T lo hi legal cut
  have hit := (actual_sparse_membership.mp cut.omitter).1
  apply FortyFourFamily20258.of_member (by omega) (by omega : m+1≤N) legal hit cut.crooked
  rw [cut.size]
  have bound := Nat.mul_le_mul (show m-1≤28 by omega) sm
  omega

theorem bandB : FiniteCuts19227.Band 68 237 10000 10999 :=
  FiniteCuts19227.large (q:=.marked ⟨68,200,30,7900⟩) (pc:=0)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

open ConcentratedBlocks20258 FirstSparseCut20258

private def wide (a b : ℕ) : Prop :=
  let q := ConcentratedBlocks20258.Source.uniform 238
  let x := max (q.head 0) ((82*b+99)/100)
  let h := q.head x
  PopulationCut20258.Valid (block a b 238 (b/12) 0 82 h) 0
    ((b/12-1)*(b/12)+1) q.minimum h (q.debt b)

private instance (a b : ℕ) : Decidable (wide a b) := by unfold wide; infer_instance

private def verified (top : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (top<a)
  | a, b::bs => decide (a≤b ∧ b/12+1≤a ∧ wide a b) && verified top (b+1) bs

private theorem last {a b : ℕ} (ns : List ℕ) (ok : verified b a ns=true)
    {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (low : a≤N) (high : N≤b) (legal : Legal (Ground N) F)
    (cut : Cut N F m c T) (big : 238≤m) : F.card≤B N := by
  induction ns generalizing a with
  | nil => have : b<a := of_decide_eq_true ok; omega
  | cons n ns ih =>
    simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases fit : N≤n
    · have pay : FiniteCuts19227.Band 238 (n/12) a n :=
        FiniteCuts19227.large (q:=.uniform 238) (pc:=82)
          (by decide) ok.1.1 ok.1.2.1 (by decide) ok.1.2.2
      exact pay m big (by have := cut.sparse; omega) low fit legal cut
    exact ih ok.2 (by omega)

theorem bandC {N m : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (low : 10000≤N) (high : N≤10999) (legal : Legal (Ground N) F)
    (cut : Cut N F m c T) (big : 238≤m) : F.card≤B N :=
  last [10099,10199,10299,10399,10499,10599,10699,10799,10899,10999] (by decide +kernel)
    low high legal cut big

end JSP233.SpacingWindow
