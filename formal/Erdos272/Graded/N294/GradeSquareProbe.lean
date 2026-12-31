module

public import Erdos272.Graded.N400.GradeSeries
public import Erdos272.Graded.N310.GradePeakProbe
public import Erdos272.Graded.N294.GradeSquareForce
public import Erdos272.Graded.N310.GradeQuadLimit
import all Erdos272.Graded.N400.GradeOmitTest
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradePeak.Panel
open StarCompletion GradeWindow GradeMass
open GradeTern (three)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open GradeOmit (payment Band Front baseline fitsAll tariff adjusted)
open RowWindow (Row)
open GradeTwin (widths pick)
open GradeGaps (Rates cells short bands)
open GradeFour (four)
open GradeSquare (due force owedPair)
open GradeCentre (quote)
open GradeOmit (BandPrice)
open JointWindow (chargeAt)
open GradeFork (peak beneath)
open GradeRelay (square earlier_at Frame)
open GradeSweep (D R)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def fee (n k m h s u v e p a b : ℕ) := GradeSquare.bill n k m h s u v e p b a

def taxes (n m r h : ℕ) (w : ℕ → ℕ → ℕ) (a b : ℕ) (ys : List ℕ) (v : ℕ)
    (other : Bool) :=
  let y := chargeAt ys m 2 h a
  let x := min y (chargeAt ys m 2 h v)
  let e := D n (if other then b else m)
  let z := min (boxes (GradeFour.cost n) m b v other) (min (GradeFour.cost n 1 m+GradeFour.base n (v-1) (v-1)) (GradeFour.base n m b))
  let q := min (boxes (GradeTern.cost n) m b v other) (min (GradeTern.cost n 1 m+GradeTern.base n (v-1) (v-1)) (GradeTern.base n m b))
  let fixed := x*e+(y-x)*(if v=r then e else n)
  if 4<a ∧ 6<v ∧ v≤14 ∧ v≠r then
    let X := min y (chargeAt ys m 2 h (v+1))
    let Z := max X x
    max (w (min z (GradeFour.top n m v)) (min q (GradeTern.top n m v))+fixed)
      (w z q+X*e+(Z-X)*min (D n m) (GradePacking.threshold n m a 4)+(y-Z)*n)
  else w z q+fixed

def charge (n m r h : ℕ) (w : ℕ → ℕ → ℕ) (a b : ℕ) (ys : List ℕ) (v : ℕ) :=
  if v=m then
    let y := chargeAt ys m 2 h a
    let x := min y (chargeAt ys m 2 h (b+1))
    let z := GradeFour.base n m b
    let q := GradeTern.base n m b
    max (w z q+max y (x*n)) (w (z-(n+7)) (q-(n+2))+y*n)
  else
    let f := taxes n m r h w a b ys v
    if b<v then max (f false) (f true) else f false

def check (u3 edge p : ℕ) (n m r j u h : ℕ) (q : List (ℕ × ℕ)) (w s : ℕ) (ys : List ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (cap<a)
  | a, b::bs =>
    let cost := peak j (u+1) (charge n m r h (fee n (a-1) m h s u3 w edge p) a b ys)
    decide (a≤b ∧ b≤m ∧ fitsAll (baseline true n m) q n (a-1) h cost=true) &&
      check u3 edge p n m r j u h q w s ys cap (b+1) bs

/-- Price the front and its first dense prefix. -/
def probe (levels : List ℕ) (u3 u4 E s m r j u k h : ℕ) (ρ : Rates) (cap : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  (bands n 0 (widths levels n m k)).all fun a =>
  let q := [quote a E rs ts n m m k h ρ]
  check u3 a.w (GradeGaps.sheet a rs ts n m m k h).1 n m r j u h q u4 s ys cap 3 bs

theorem stop {levels : List ℕ} {u3 u4 E s m r j u h : ℕ} {ρ : Rates} {low high k cap : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤low ∧ high≤317 ∧ 4≤j ∧ r<m ∧ 7≤k ∧ k≤m ∧ (high+1)/2≤h ∧ s+2≤low)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true ∧ rate rs=0 ∧ rate ts=0)
    (localTest : short E ρ (.pin 225 3 u3 :: .pin 225 4 u4 :: rs) ts k m h 2 ys=true)
    (checks : cells E ((.pin 225 3 u3 :: .pin 225 4 u4 :: rs)++ts) m h ρ 2 ns=true)
    (tab : (List.range' low (high+1-low)).all (probe levels u3 u4 E s m r j u k h ρ cap rs ts ys bs)=true) :
    Front true low high m r j u cap := by
  intro N F c T P v lo hi law bad cut hp pt top least jv vu vm frame
  obtain ⟨start,endN,pos,rm,small,km,ht,lim⟩ := bounds
  have each := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨H,hH,side⟩ := pick levels law (by omega) m k
  have row := List.all_eq_true.mp each _ hH
  let q := [quote H E rs ts N m m k h ρ]
  let W := u4
  let pay := (GradeGaps.sheet H rs ts N m m k h).1
  have select {a} (bs : List ℕ) (ap : a≤P.card)
      (test : check u3 H.w pay N m r j u h q W s ys cap a bs=true) :
      ∃ i b,a≤ i ∧ i≤P.card ∧ P.card≤b ∧ b≤m ∧
        fitsAll (baseline true N m) q N (i-1) h (peak j (u+1) (charge N m r h (fee N (i-1) m h s u3 W H.w pay) i b ys))=true := by
    induction bs generalizing a with
    | nil => simp [check] at test; omega
    | cons b bs ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
      by_cases sm : P.card≤b
      · exact ⟨a,b,le_rfl,ap,sm,test.1.2.1,test.1.2.2⟩
      obtain ⟨i,d,e,z⟩ := ih (by omega) test.2
      exact ⟨i,d,by omega,z⟩
  obtain ⟨i,b,first',ip,pb,bm,paid⟩ := select bs pt row
  let w := fee N (i-1) m h s u3 W H.w pay
  let debit := owedPair F N i h u3 W pay
  have paidBoth {z q} (cap : four F≤z) (cap3 : three F≤q) : debit≤w z q :=
    due (by omega) (by omega) law cut (by omega) (fun e => (side.1 e).1) cap3 cap
  let bill := peak j (u+1) (charge N m r h w i b ys)
  have plus (l t : ℕ) := force (w:=u3) (W:=u4) (v:=l) (V:=t) (D:=bill)
    (by omega : 290≤N) (by omega) law bad.2 cut ⟨small,km⟩ (by omega) tall
    ok checks localTest (by omega : 2≤ i) (fun S hs => ip.trans (least S hs)) side paid
  let y := chargeAt ys m 2 h i
  let x := min y (chargeAt ys m 2 h v)
  have need (l : ℕ) :
      let d := min y (chargeAt ys m 2 h l)
      bill<debit+d*(before F m).card+(y-d)*(before F l).card := by
    simpa only [max_self,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using plus l l
  have sparse := cut.sparse
  have z := GradeFour.plain (by omega) law cut hp (Finset.card_pos.mp (by omega)) pb bm (by omega)
  have q' := GradeTern.plain (by omega) law cut hp (Finset.card_pos.mp (by omega)) pb bm (by omega)
  have seen : charge N m r h w i b ys v≤bill :=
    beneath (charge N m r h w i b ys) jv (Nat.lt_succ_of_le vu)
  unfold charge at seen
  by_cases eq : v=m
  · rw [ite_eq_left eq] at seen
    have low' := frame.1.1 (by omega)
    rw [eq] at low'
    have total {d q e} (f : four F≤d) (g : three F≤q) (count : (before F m).card≤e) :
        bill<w d q+y*e := by
      have req := need m
      let X := min y (chargeAt ys m 2 h m)
      have xy : X≤y := min_le_left ..
      have expand : w d q+y*e=w d q+X*e+(y-X)*e := by
        rw [add_assoc,←Nat.add_mul,Nat.add_sub_of_le xy]
      rw [expand]
      exact req.trans_le (Nat.add_le_add (Nat.add_le_add (paidBoth f g)
        (Nat.mul_le_mul_left _ count)) (Nat.mul_le_mul_left _ count))
    by_cases few : (before F m).card≤1
    · have hit := total z q' few
      rw [Nat.mul_one] at hit
      exact hit.not_ge ((Nat.add_le_add_left (le_max_left ..) _).trans
        (le_trans (le_max_left ..) seen))
    by_cases one : (before F (b+1)).Nonempty
    · exact (total (GradeFour.second (by omega) law cut bm (by omega) one (by omega))
        (GradeTern.second (by omega) law cut bm (by omega) one (by omega)) low').not_ge
        ((le_max_right ..).trans seen)
    have none := Finset.not_nonempty_iff_eq_empty.mp one
    apply (need (b+1)).not_ge
    rw [none,Finset.card_empty,Nat.mul_zero,Nat.add_zero]
    exact (le_max_of_le_left (Nat.add_le_add (paidBoth z q')
      (le_max_of_le_right (Nat.mul_le_mul_left _ low')))).trans seen
  rw [ite_eq_right eq] at seen
  have vl : v<m := by omega
  obtain ⟨other,allow,l4,l3,cnt⟩ := GradePeak.bounds (by omega) law cut hp (by omega) pb vl (frame.2.1 vl)
  have here : taxes N m r h w i b ys v other≤bill := by
    dsimp only at seen
    split at seen
    · cases other
      · exact (le_max_left ..).trans seen
      exact (le_max_right ..).trans seen
    cases other
    · exact seen
    exact False.elim (by have := allow rfl;omega)
  have cheaper := pair (by omega) law cut (by omega) vl (frame.2.2 vl) (frame.2.1 vl)
  have d : (before F m).card≤GradeSweep.D N m := by
    have := cut.sparse
    have e := degreeBudget_closed N m (by omega) (by omega)
    rw [Nat.choose_two_right] at e
    exact (GradeWeight.rooted law cut (Finset.Subset.refl _)).trans (by unfold GradeSweep.D; omega)
  have cap4 := le_min l4 (le_min cheaper.1 z)
  have cap3 := le_min l3 (le_min cheaper.2 q')
  have first : (before F v).card≤(if v=r then D N (if other then b else m) else N) := by
    split
    · refine le_trans (Finset.card_le_card ?_) cnt
      intro S hs
      obtain ⟨i,q⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨i,q.trans_le vm⟩
    exact frame.1.1 (by assumption)
  have normal {z q} (hz : four F≤z) (hq : three F≤q) :
      bill<w z q+(x*D N (if other then b else m)+(y-x)*(if v=r then D N (if other then b else m) else N)) := by
    rw [←add_assoc]
    exact (need v).trans_le (Nat.add_le_add (Nat.add_le_add (paidBoth hz hq)
      (Nat.mul_le_mul_left _ cnt)) (Nat.mul_le_mul_left _ first))
  unfold taxes at here
  dsimp only at here
  by_cases pick : 4 < i ∧ 6<v ∧ v≤14 ∧ v≠r
  swap
  · rw [ite_eq_right pick] at here
    exact (normal cap4 cap3).not_ge here
  rw [ite_eq_left pick] at here
  by_cases many : GradePacking.threshold N m i 4<(before F (v+1)).card
  · have extra := GradeFour.dense (by omega) (by omega) law cut vl (by omega)
      (by omega) (by omega) (fun S hs => ip.trans (least S hs)) many
    have extra3 := GradeTern.dense (by omega) (by omega) law cut vl (by omega)
      (by omega) (by omega) (fun S hs => ip.trans (least S hs)) many
    exact (normal (le_min cap4 extra) (le_min cap3 extra3)).not_ge ((le_max_left ..).trans here)
  have smaller : (before F (v+1)).card≤GradeSweep.D N m := by
    refine le_trans (Finset.card_le_card ?_) d
    intro S hs
    obtain ⟨i,q⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨i,by omega⟩
  apply (plus v (v+1)).not_ge
  refine le_trans (le_max_of_le_right ?_) here
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (paidBoth cap4 cap3) (Nat.mul_le_mul_left _ cnt))
    (Nat.mul_le_mul_left _ (le_min smaller (le_of_not_gt many))))
    (Nat.mul_le_mul_left _ (frame.1.1 (by omega)))

end JSP233.GradePeak.Panel
