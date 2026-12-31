module

public import Erdos272.Graded.N400.GradeSeries
public import Erdos272.Graded.N318.GradeTrioForce
public import Erdos272.Graded.N318.GradeTrioDense
public import Erdos272.Graded.N318.GradeTrioShort
import all Erdos272.Graded.N400.GradeOmitTest
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeTrio
open StarCompletion GradeWindow GradeMass
open GradePivot (Caps)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open GradeOmit (payment Band Front baseline fitsAll tariff adjusted)
open RowWindow (Row)
open GradeBlank (owed)
open GradeGaps (Rates cells short bands widths)
open GradeCorner (due)
open GradeCentre (pick quote)
open GradeOmit (BandPrice)
open JointWindow (chargeAt)
open GradeFork (peak beneath)
open GradeRelay (square earlier_at Frame)
open GradeSweep (D R)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def basic (n m r h : ℕ) (w : ℕ → ℕ) (a b : ℕ) (dense : Bool) (ys : List ℕ) (v : ℕ) :=
  let y := chargeAt ys m 2 h a
  let x := min y (chargeAt ys m 2 h v)
  let z := PrefixCost.ordinary (adjusted n m) m b
  let d := D n m
  if v=m then
    let a' := base n m b
    let x' := min y (chargeAt ys m 2 h (b+1))
    max (w a'+max y (x'*n)) (w (a'-(n+20))+y*n)
  else
  let u := min z (GradeLow.ceiling (adjusted n m) m v)
  let u := if dense then min u (top n m v) else u
  if v=r then w u+y*d else
  let pay := fun l e g => w l+x*e+(y-x)*g
  if v≤b then pay u d n else
  let early := fun l e => max (pay (min u l) e 1) (pay (min (min u l) (square (adjusted n m) m v)) e n)
  max (early (R (adjusted n m) b v) (D n b)) (early (R (adjusted n m) 1 m+R (adjusted n m) (b-1) (v-1)) d)

/-- At a dense prefix the extra pair of intersections reduces the mass.
Otherwise move one layer forward and use the actual population bound. -/
def charge (n m r h : ℕ) (w : ℕ → ℕ) (a b s : ℕ) (ys : List ℕ) (v : ℕ) :=
  if 0<s ∧ 4<a ∧ 6<v ∧ v≤14 ∧ v≠r ∧ v<m then
    let y := chargeAt ys m 2 h a
    let x := min y (chargeAt ys m 2 h (v+1))
    let p := max x (min y (chargeAt ys m 2 h v))
    let z := min (PrefixCost.ordinary (adjusted n m) m b) (GradeLow.ceiling (adjusted n m) m v)
    let l := if v≤b then z else min z (max (R (adjusted n m) b v) (R (adjusted n m) 1 m+R (adjusted n m) (b-1) (v-1)))
    max (basic n m r h w a b true ys v)
      (w l+x*D n m+(p-x)*min (D n m) (GradePacking.threshold n m a 4)+(y-p)*n)
  else basic n m r h w a b false ys v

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
  have need (l : ℕ) := GradeCentre.force (v:=l) (D:=peak j (u+1) (charge N m r h w i b s ys)) (by omega : 290≤N) (by omega) law bad.2 cut ⟨small,km⟩ (by omega) tall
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
  have normal (lt : v<m) (dense : Bool) (ok : dense=true → mass F≤GradeTrio.top N m v) :
      owed F N i h W+x*(before F m).card+(y-x)*(before F v).card≤basic N m r h w i b dense ys v := by
    unfold basic
    dsimp only
    rw [ite_eq_right (ne_of_lt lt)]
    let l := min (PrefixCost.ordinary (adjusted N m) m b) (GradeLow.ceiling (adjusted N m) m v)
    have prior : mass F≤l := le_min z (cheap lt)
    have cap : mass F≤(if dense then min l (GradeTrio.top N m v) else l) := by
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
  by_cases vm' : v=m
  · rw [ite_eq_right (by omega)] at seen
    unfold basic at seen
    dsimp only at seen
    rw [ite_eq_left vm'] at seen
    have sparse := cut.sparse
    have fee := plain (by omega) law cut hp (Finset.card_pos.mp (by omega)) pb bm (by omega)
    have low' := frame.1.1 (by omega)
    rw [vm'] at low'
    have total {d} (cost : mass F≤d) (e : ℕ) (count : (before F m).card≤e) :
        owed F N i h W+x*(before F m).card+(y-x)*(before F v).card≤w d+y*e :=
      base cost count (by rwa [vm'])
    by_cases few : (before F m).card≤1
    · apply (need v).not_ge
      refine (total fee 1 few).trans ?_
      rw [Nat.mul_one]
      exact (le_max_of_le_left (Nat.add_le_add_left (le_max_left ..) _)).trans seen
    by_cases one : (before F (b+1)).Nonempty
    · have paid' := second (by omega) law cut bm (by omega) one (by omega)
      exact (need v).not_ge ((le_max_of_le_right (total paid' N low')).trans seen)
    have none := Finset.not_nonempty_iff_eq_empty.mp one
    apply (need (b+1)).not_ge
    rw [none,Finset.card_empty,Nat.mul_zero,Nat.add_zero]
    exact (le_max_of_le_left (Nat.add_le_add (price fee)
      (le_max_of_le_right (Nat.mul_le_mul_left _ low')))).trans seen
  have vl : v<m := by omega
  by_cases pick : 0<s ∧ 4 < i ∧ 6<v ∧ v≤14 ∧ v≠r ∧ v<m
  swap
  · rw [ite_eq_right pick] at seen
    exact (need v).not_ge ((normal vl false (by simp)).trans seen)
  rw [ite_eq_left pick] at seen
  by_cases many : GradePacking.threshold N m i 4<(before F (v+1)).card
  · have high := GradeTrio.dense (by omega) (by omega) law cut (by omega) (by omega)
      (by omega) (by omega) (fun S hs => ip.trans (least S hs)) many
    exact (need v).not_ge ((le_max_of_le_left (normal vl true (fun _ => high))).trans seen)
  have plus := force (v:=v) (V:=v+1) (D:=peak j (u+1) (charge N m r h w i b s ys)) (by omega : 290≤N)
    (by omega) law bad.2 cut ⟨small,km⟩ (by omega) tall ok checks localTest
    (by omega : 2≤ i) (fun S hs => ip.trans (least S hs)) side paid
  have smaller : (before F (v+1)).card≤GradeSweep.D N m := by
    refine le_trans (Finset.card_le_card ?_) d
    intro S hs
    obtain ⟨i,q⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨i,by omega⟩
  apply plus.not_ge
  refine le_trans (le_max_of_le_right ?_) seen
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (price ?_) (Nat.mul_le_mul_left _ d))
    (Nat.mul_le_mul_left _ (le_min smaller (le_of_not_gt many))))
    (Nat.mul_le_mul_left _ (frame.1.1 (by omega)))
  have cap := le_min z (cheap (by omega))
  split
  · exact cap
  refine le_min cap ?_
  rcases GradeSweep.caps_at tar law cut hp (by omega) pb (by omega) (by omega : v<m)
      (frame.2.1 (by omega)) with ⟨a,_⟩|⟨b,_⟩
  · exact le_max_of_le_right a
  exact le_max_of_le_left b

end JSP233.GradeTrio
