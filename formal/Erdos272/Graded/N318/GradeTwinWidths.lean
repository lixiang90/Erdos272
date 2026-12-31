module

public import Erdos272.Graded.N318.GradeTwinSweep
import all Erdos272.Graded.N339.GradeGapsBands
public import Erdos272.Graded.N318.GradeThirdForce
public import Erdos272.Graded.N318.GradeThirdHeight
public import Erdos272.Graded.N318.GradeTrioLate
import all Erdos272.Graded.N400.GradeOmitTest
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeTwin
open StarCompletion GradeWindow GradeMass
open GradeCentre (quote Holds)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open GradeOmit (Eligible baseline fitsAll)
open RowWindow (Row)
open GradeBlank (owed)
open GradeGaps (Rates cells short bands)
open GradeCorner (due)
open GradeOmit (BandPrice ready Dense)
open GradeTern (Caps Band payment force)
open JointWindow (chargeAt)
open GradeFork (peak beneath)
open GradeRelay (square earlier_at Frame)
open GradeSweep (D R)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

/-- The widths can be packed more tightly around the active part
of the range of the step-one population. -/
def widths (levels : List ℕ) (n m j : ℕ) :=
  let floor := 4*max (GradeTwice.count n (m-2)) (GradeTwice.count n (j-2))+2
  (levels.map (fun a => max (n*a/100) floor)).filter fun w =>
    decide (3*n≤5*(w+1) ∧ w≤n ∧ 4*GradeTwice.count n (m-2)+2≤w ∧ 4*GradeTwice.count n (j-2)+2≤w)

private theorem chooseBand (levels : List ℕ) (n m j i : ℕ) (cap : i≤(n+1)^2/4) :
    ∃ t∈bands n 0 (widths levels n m j), (t.w≠0 → Dense n t.w i ∧ ready n t.w m ∧ ready n t.w j) ∧
      i≤t.u := by
  have step (bs : List ℕ) (ok : ∀ b∈bs,3*n≤5*(b+1) ∧ b≤n ∧ ready n b m ∧ ready n b j)
      (a : ℕ) (valid : a≠0 → Dense n a i ∧ ready n a m ∧ ready n a j) :
      ∃ t∈bands n a bs,(t.w≠0 → Dense n t.w i ∧ ready n t.w m ∧ ready n t.w j) ∧ i≤t.u := by
    induction bs generalizing a with
    | nil => exact ⟨_,List.mem_cons_self,valid,cap⟩
    | cons b bs ih =>
      by_cases h : i≤GradeBracket.cutoff n b
      · exact ⟨_,List.mem_cons_self,valid,h⟩
      have good := ok b List.mem_cons_self
      obtain ⟨t,y,x⟩ := ih (fun w z => ok w (List.mem_cons_of_mem b z)) b
        (fun _ => ⟨⟨lt_of_not_ge h,good.1,good.2.1⟩,good.2.2⟩)
      exact ⟨t,List.mem_cons_of_mem _ y,x⟩
  apply step (widths levels n m j) _ 0 (by simp)
  intro b h
  unfold ready
  unfold widths at h
  exact of_decide_eq_true (List.mem_filter.mp h).2

theorem pick {N : ℕ} {F : Finset (Finset ℤ)} (levels : List ℕ)
    (law : Legal (Ground N) F) (pos : 1≤N) (m j : ℕ) :
    ∃ b∈bands N 0 (widths levels N m j), Holds F N m j b :=
  chooseBand _ _ _ _ _ (GradeGaps.upper law pos)

/-- Pack the terminal populations with a common near-endpoint price. -/
def test (levels : List ℕ) (u3 E s o m t l j h : ℕ) (ρ : Rates) (L : ℕ → List Caps) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  (bands n 0 (widths levels n l j)).all fun a =>
  let q := [quote a E rs ts n o l j h ρ]
  let Y := chargeAt ys l (t-1) h t
  let X := min Y (chargeAt ys l (t-1) h m)
  let cost := (L n).map (payment u3 (GradeCorner.bill n (t-1) o h s (rate rs+rate ts) a.w) X Y)
  fitsAll (baseline true n o) q n (t-1) h (cost.foldr max 0)

theorem certify {levels : List ℕ} {u3 E s o a m t l high h : ℕ} {ρ : Rates} {L : ℕ → List Caps} (rs ts : List Row) (bs : List ℕ)
    (j : ℕ) (ys : List ℕ)
    (bounds : 290≤a ∧ high≤399 ∧ 2≤t ∧ 7≤j ∧ j≤l ∧ (high+1)/2≤h ∧ 7≤o ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells E ((.pin 225 3 u3 :: rs)++ts) l h ρ 2 bs=true) (localTest : short E ρ (.pin 225 3 u3 :: rs) ts j l h (t-1) ys=true)
    (globalTest : (List.range' a (high+1-a)).all (test levels u3 E s o m t l j h ρ L rs ts ys)=true) :
    Band a high m t l L o := by
  obtain ⟨first,top,len,u,v,height,seven,lim⟩ := bounds
  intro N F c T lo hi law bad cut least b hb caps
  have each := List.all_eq_true.mp globalTest N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨a',ha',side⟩ := pick levels law (by omega) l j
  have tab := List.all_eq_true.mp each _ ha'
  have need := force (v:=m) (V:=m) (w:=u3) (D:=((L N).map (payment u3
    (GradeCorner.bill N (t-1) o h s (rate rs+rate ts) a'.w)
    (min (chargeAt ys l (t-1) h t) (chargeAt ys l (t-1) h m)) (chargeAt ys l (t-1) h t))).foldr max 0) (by omega : 290≤N) (by omega) law bad.2 cut ⟨by omega,v⟩
    (by omega) tall ok checks localTest len least side tab
  simp only [max_self,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at need
  have dom (x : ℕ) (L : List ℕ) (mem : x∈L) : x≤L.foldr max 0 := by
    induction L with
    | nil => simp at mem
    | cons a L ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp mem with e|mem
      · exact e.le.trans (le_max_left ..)
      exact (ih mem).trans (le_max_right ..)
  apply not_le_of_gt need
  refine le_trans ?_ (dom _ _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (due (by omega) (by omega) law cut seven (by omega) (fun e => (side.1 e).1) caps.1)
    (Nat.mul_le_mul_left _ caps.2.1)) (Nat.mul_le_mul_left _ caps.2.2.1)) (Nat.mul_le_mul_left _ caps.2.2.2)

end JSP233.GradeTwin
