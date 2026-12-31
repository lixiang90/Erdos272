module

public import Erdos272.Graded.N310.GradeQuadProbe
import all Erdos272.Graded.N339.GradeGapsBands
public import Erdos272.Graded.N318.GradeThirdForce
public import Erdos272.Graded.N318.GradeThirdHeight
public import Erdos272.Graded.N318.GradeTrioLate
import all Erdos272.Graded.N400.GradeOmitTest
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeQuad
open StarCompletion GradeWindow GradeMass
open GradeCentre (quote Holds)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open GradeOmit (Eligible baseline fitsAll)
open RowWindow (Row)
open GradeBlank (owed)
open GradeGaps (Rates cells short bands)
open GradeFour (four due force owedPair)
open GradeOmit (BandPrice ready Dense)

open JointWindow (chargeAt)
open GradeFork (peak beneath)
open GradeRelay (square earlier_at Frame)
open GradeSweep (D R)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

open GradeTwin (widths pick)
open GradeTern (three Caps)

def payment (f : ℕ → ℕ → ℕ) (x y : ℕ) (b : Caps) :=
  f b.z b.three+x*b.all+(y-x)*b.early

def Band (a high m t l : ℕ) (L : ℕ → List Caps) (o : ℕ := l) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
    a≤N → N≤high → Legal (Ground N) F → Eligible true N o F → Cut N F o c T →
    (∀ S∈F,t≤S.card) → ∀ b∈L N,four F≤b.z ∧ three F≤b.three ∧
      (before F l).card≤b.all ∧ (before F m).card≤b.early → False

/-- Pack the terminal populations with a common near-endpoint price. -/
def test (levels : List ℕ) (u3 u4 E s o m t l j h : ℕ) (ρ : Rates) (L : ℕ → List Caps) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  (bands n 0 (widths levels n l j)).all fun a =>
  let q := [quote a E rs ts n o l j h ρ]
  let Y := chargeAt ys l (t-1) h t
  let X := min Y (chargeAt ys l (t-1) h m)
  let cost := (L n).map (payment (fee n (t-1) o h s u3 u4 a.w) X Y)
  fitsAll (baseline true n o) q n (t-1) h (cost.foldr max 0)

theorem certify {levels : List ℕ} {u3 u4 E s o a m t l high h : ℕ} {ρ : Rates} {L : ℕ → List Caps} (rs ts : List Row) (bs : List ℕ)
    (j : ℕ) (ys : List ℕ)
    (bounds : 290≤a ∧ high≤317 ∧ 2≤t ∧ 7≤j ∧ j≤l ∧ (high+1)/2≤h ∧ 7≤o ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true ∧ rate rs=0 ∧ rate ts=0)
    (checks : cells E ((.pin 225 3 u3 :: .pin 225 4 u4 :: rs)++ts) l h ρ 2 bs=true) (localTest : short E ρ (.pin 225 3 u3 :: .pin 225 4 u4 :: rs) ts j l h (t-1) ys=true)
    (globalTest : (List.range' a (high+1-a)).all (test levels u3 u4 E s o m t l j h ρ L rs ts ys)=true) :
    Band a high m t l L o := by
  obtain ⟨first,top,len,u,v,height,seven,lim⟩ := bounds
  intro N F c T lo hi law bad cut least b hb caps
  have each := List.all_eq_true.mp globalTest N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨a',ha',side⟩ := pick levels law (by omega) l j
  have tab := List.all_eq_true.mp each _ ha'
  have need := force (v:=m) (V:=m) (w:=u3) (W:=u4) (D:=((L N).map (payment
    (fee N (t-1) o h s u3 u4 a'.w)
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
  exact Nat.add_le_add (Nat.add_le_add (due (by omega) (by omega) law cut (by omega) (fun e => (side.1 e).1) caps.2.1 caps.1) (Nat.mul_le_mul_left _ caps.2.2.1)) (Nat.mul_le_mul_left _ caps.2.2.2)

end JSP233.GradeQuad
