module

public import Erdos272.Graded.N400.GradeSeries
public import Erdos272.Graded.N339.GradeCentreForce
import all Erdos272.Graded.N400.GradeOmitTest
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeCentre
open StarCompletion GradeWindow GradeMass
open GradePivot (Caps)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open GradeOmit (payment Band Front baseline fitsAll charge tariff basic adjusted)
open RowWindow (Row)
open GradeBlank (owed)
open GradeGaps (Rates cells short bands widths)
open GradeCorner (due)
open GradeOmit (BandPrice)
open JointWindow (chargeAt)
open GradeFork (peak beneath)
open GradeRelay (square earlier_at Frame)
open GradeSweep (D R)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

/-- Pack the terminal populations with a common near-endpoint price. -/
def test (E s o m t l j h : ℕ) (ρ : Rates) (L : ℕ → List Caps) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  (bands n 0 (widths n l j)).all fun a =>
  let q := [quote a E rs ts n o l j h ρ]
  let Y := chargeAt ys l (t-1) h t
  let X := min Y (chargeAt ys l (t-1) h m)
  let cost := (L n).map (payment (GradeCorner.bill n (t-1) o h s (rate rs+rate ts) a.w) X Y)
  fitsAll (baseline true n o) q n (t-1) h (cost.foldr max 0)

theorem certify {E s o a m t l high h : ℕ} {ρ : Rates} {L : ℕ → List Caps} (rs ts : List Row) (bs : List ℕ)
    (j : ℕ) (ys : List ℕ)
    (bounds : 290≤a ∧ high≤399 ∧ 2≤t ∧ 7≤j ∧ j≤l ∧ (high+1)/2≤h ∧ 7≤o ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells E (rs++ts) l h ρ 2 bs=true) (localTest : short E ρ rs ts j l h (t-1) ys=true)
    (globalTest : (List.range' a (high+1-a)).all (test E s o m t l j h ρ L rs ts ys)=true) :
    Band a high m t l L o := by
  obtain ⟨first,top,len,u,v,height,seven,lim⟩ := bounds
  intro N F c T lo hi law bad cut least b hb caps
  have each := List.all_eq_true.mp globalTest N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨a',ha',side⟩ := pick law (by omega) l j
  have tab := List.all_eq_true.mp each _ ha'
  have need := force (v:=m) (D:=((L N).map (payment
    (GradeCorner.bill N (t-1) o h s (rate rs+rate ts) a'.w)
    (min (chargeAt ys l (t-1) h t) (chargeAt ys l (t-1) h m)) (chargeAt ys l (t-1) h t))).foldr max 0) (by omega : 290≤N) (by omega) law bad.2 cut ⟨by omega,v⟩
    (by omega) tall ok checks localTest len least side tab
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
  exact Nat.add_le_add (Nat.add_le_add (due (by omega) (by omega) law cut seven (by omega) (fun e => (side.1 e).1) caps.1)
    (Nat.mul_le_mul_left _ caps.2.1)) (Nat.mul_le_mul_left _ caps.2.2)

def check (edge : ℕ) (n m r j u h : ℕ) (q : List (ℕ × ℕ)) (w s : ℕ) (ys : List ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (cap<a)
  | a, b::bs =>
    let cost := peak j (u+1) (charge n m r h (GradeCorner.bill n (a-1) m h s w edge) a b s ys)
    decide (a≤b ∧ b≤m ∧ fitsAll (baseline true n m) q n (a-1) h cost=true) &&
      check edge n m r j u h q w s ys cap (b+1) bs

/-- Price the front and its first dense prefix. -/
def probe (E s m r j u k h : ℕ) (ρ : Rates) (cap : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  (bands n 0 (widths n m k)).all fun a =>
  let q := [quote a E rs ts n m m k h ρ]
  check a.w n m r j u h q (rate rs+rate ts) s ys cap 3 bs

theorem stop {E s m r j u h : ℕ} {ρ : Rates} {low high k cap : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤low ∧ high≤399 ∧ 4≤j ∧ r<m ∧ 7≤k ∧ k≤m ∧ (high+1)/2≤h ∧ s+2≤low)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (localTest : short E ρ rs ts k m h 2 ys=true)
    (checks : cells E (rs++ts) m h ρ 2 ns=true)
    (tab : (List.range' low (high+1-low)).all (probe E s m r j u k h ρ cap rs ts ys bs)=true) :
    Front true low high m r j u cap := by
  intro N F c T P v lo hi law bad cut hp pt top least jv vu vm frame
  obtain ⟨start,endN,pos,rm,small,km,ht,lim⟩ := bounds
  have each := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨H,hH,side⟩ := pick law (by omega) m k
  have row := List.all_eq_true.mp each _ hH
  let q := [quote H E rs ts N m m k h ρ]
  let W := rate rs+rate ts
  have select {a} (bs : List ℕ) (ap : a≤P.card)
      (test : check H.w N m r j u h q W s ys cap a bs=true) :
      ∃ i b,a≤ i ∧ i≤P.card ∧ P.card≤b ∧ b≤m ∧
        fitsAll (baseline true N m) q N (i-1) h (peak j (u+1) (charge N m r h (GradeCorner.bill N (i-1) m h s W H.w) i b s ys))=true := by
    induction bs generalizing a with
    | nil => simp [check] at test; omega
    | cons b bs ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
      by_cases sm : P.card≤b
      · exact ⟨a,b,le_rfl,ap,sm,test.1.2.1,test.1.2.2⟩
      obtain ⟨i,d,e,z⟩ := ih (by omega) test.2
      exact ⟨i,d,by omega,z⟩
  obtain ⟨i,b,first',ip,pb,bm,paid⟩ := select bs pt row
  let w := GradeCorner.bill N (i-1) m h s W H.w
  have price {l} (cap : mass F≤l) : owed F N i h W≤w l :=
    due (by omega) (by omega) law cut (by omega) (by omega) (fun e => (side.1 e).1) cap
  have need (l : ℕ) := force (v:=l) (D:=peak j (u+1) (charge N m r h w i b s ys)) (by omega : 290≤N) (by omega) law bad.2 cut ⟨small,km⟩ (by omega) tall
    ok checks localTest (by omega : 2≤ i) (fun S hs => ip.trans (least S hs)) side paid
  let tar := tariff (m:=m) (show N≤720 by omega)
  have width := tar.width
  have cheap (lt : v<m) : mass F≤GradeLow.ceiling (adjusted N m) m v := by
    have := cut.sparse
    have z := GradeBlock.dense_prefix_at tar (by omega) law cut v (by omega) lt (frame.2.2 lt)
    unfold GradeLow.ceiling
    omega
  have z : mass F≤PrefixCost.ordinary (adjusted N m) m b :=
    tar.simple law cut hp (by omega) pb bm
  have d : (before F m).card≤GradeSweep.D N m := by
    have := cut.sparse
    have e := degreeBudget_closed N m (by omega) (by omega)
    rw [Nat.choose_two_right] at e
    exact (GradeWeight.rooted law cut (Finset.Subset.refl _)).trans (by unfold GradeSweep.D; omega)
  let y := chargeAt ys m 2 h i
  let x := min y (chargeAt ys m 2 h v)
  have xy : x≤y := min_le_left ..
  have base {l e} (hl : mass F≤l) (he : (before F m).card≤e) (hg : (before F v).card≤e) :
      owed F N i h W+x*(before F m).card+(y-x)*(before F v).card≤w l+y*e := by
    have eq : w l+y*e=w l+x*e+(y-x)*e := by
      rw [add_assoc,←Nat.add_mul,Nat.add_sub_of_le xy]
    rw [eq]
    exact Nat.add_le_add (Nat.add_le_add (price hl) (Nat.mul_le_mul_left _ he))
      (Nat.mul_le_mul_left _ hg)
  have pay {l e g} (hl : mass F≤l) (he : (before F m).card≤e) (hg : (before F v).card≤g) :
      owed F N i h W+x*(before F m).card+(y-x)*(before F v).card≤w l+x*e+(y-x)*g :=
    Nat.add_le_add (Nat.add_le_add (price hl) (Nat.mul_le_mul_left _ he))
      (Nat.mul_le_mul_left _ hg)
  have normal (dense : Bool) (ok : dense=true → mass F≤GradeCrowd.limit (adjusted N m) m v) :
      owed F N i h W+x*(before F m).card+(y-x)*(before F v).card≤basic N m r h w i b dense ys v := by
    unfold basic
    dsimp only
    split
    · rename_i eqv
      have few := frame.1.1 (by omega)
      exact base z (by rwa [←eqv]) few
    have lt : v<m := by omega
    let l := min (PrefixCost.ordinary (adjusted N m) m b) (GradeLow.ceiling (adjusted N m) m v)
    have prior : mass F≤l := le_min z (cheap lt)
    have cap : mass F≤(if dense then min l (GradeCrowd.limit (adjusted N m) m v) else l) := by
      split
      · exact le_min prior (ok ‹_›)
      exact prior
    by_cases first : v=r
    · rw [ite_eq_left first]
      apply base cap d
      apply le_trans _ d
      apply Finset.card_le_card
      intro S hs
      obtain ⟨i,q⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨i,q.trans_le vm⟩
    rw [ite_eq_right first]
    have few := frame.1.1 first
    by_cases narrow : v≤b
    · rw [ite_eq_left narrow]
      exact pay cap d few
    rw [ite_eq_right narrow]
    have cases' {l e} (hl : mass F≤l) (he : (before F m).card≤e) :
        owed F N i h W+x*(before F m).card+(y-x)*(before F v).card≤
          max (w l+x*e+(y-x)*1) (w (min l (square (adjusted N m) m v))+x*e+(y-x)*N) := by
      by_cases early : (before F v).card≤1
      · exact le_max_of_le_left (pay hl he early)
      have sq := earlier_at tar law cut (by omega) lt (frame.2.1 lt) (by omega)
      exact le_max_of_le_right (pay (le_min hl sq) he few)
    rcases GradeSweep.caps_at tar law cut hp (by omega) pb (by omega) lt (frame.2.1 lt)
        with ⟨root,_⟩|⟨other,save⟩
    · exact le_max_of_le_right (cases' (le_min cap root) d)
    exact le_max_of_le_left (cases' (le_min cap other) save)
  have seen := beneath (charge N m r h w i b s ys) jv (Nat.lt_succ_of_le vu)
  unfold charge at seen
  dsimp only at seen
  by_cases pick : 0<s ∧ 4 < i ∧ 6<v ∧ v≠r ∧ v<m
  swap
  · rw [ite_eq_right pick] at seen
    exact (need v).not_ge ((normal false (by simp)).trans seen)
  rw [ite_eq_left pick] at seen
  by_cases many : GradePacking.threshold N m i 4<(before F (v+1)).card
  · have high := GradeCrowd.dense_at tar law cut (by omega) (by omega)
      (by omega) (fun S hs => ip.trans (least S hs)) many
    exact (need v).not_ge ((le_max_of_le_left (normal true (fun _ => high))).trans seen)
  apply (need (v+1)).not_ge
  refine le_trans (le_max_of_le_right ?_) seen
  refine Nat.add_le_add (Nat.add_le_add (price ?_) (Nat.mul_le_mul_left _ d))
    (Nat.mul_le_mul_left _ (le_of_not_gt many))
  have cap := le_min z (cheap (by omega))
  split
  · exact cap
  refine le_min cap ?_
  rcases GradeSweep.caps_at tar law cut hp (by omega) pb (by omega) (by omega : v<m)
      (frame.2.1 (by omega)) with ⟨a,_⟩|⟨b,_⟩
  · exact le_max_of_le_right a
  exact le_max_of_le_left b

end JSP233.GradeCentre
