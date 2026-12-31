module

public import Erdos272.Graded.N400.GradePad
public import Erdos272.Graded.N400.GradeRelay
public import Erdos272.Graded.N400.GradeSaving
public import Erdos272.Graded.N400.GradeCrowd
import all Erdos272.Graded.N400.GradeRelay
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeOmit
open StarCompletion GradeWindow GradeMass
open GradePivot (Caps)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open OffsetLine (budget)
open GradeCell (short cells)
open RowWindow (Row)
open GradeBlank (owed due net)
open JointWindow (chargeAt)
open GradeFork (peak beneath)
open GradeRelay (square earlier_at Frame)
open GradeSweep (D R)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def dropTest (s u m t j h ρ d : ℕ) (rs ts : List Row) (ys : List ℕ) (N z b : ℕ) :=
  fitsAll N (quotes rs ts N u m j h ρ) N (t-1) h
    (net N (t-1) u h s (rate rs+rate ts) z+chargeAt ys m (t-1) h t*b+h*d)

theorem trim {s N m t j h ρ d z b u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    {rs ts : List Row} {ys ns : List ℕ}
    (range : 290≤N ∧ N≤696 ∧ 2≤t ∧ 9≤j ∧ j≤m ∧ 348≤h ∧ 7≤u ∧ s+2≤N)
    (law : Legal (Ground N) F) (bad : B N<F.card) (cut : Cut N F u c T)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) m h ρ 2 ns=true) (localTest : short rs ts j m h (t-1) ys=true)
    (paid : dropTest s u m t j h ρ d rs ts ys N z b=true)
    (few : (F.filter fun S => S.card<t).card≤d)
    (cost : mass F≤z) (count : (before F m).card≤b) : False := by
  obtain ⟨lo,hi,len,small,jm,ht,seven,span⟩ := range
  have need := force (v:=t) (D:=net N (t-1) u h s (rate rs+rate ts) z+chargeAt ys m (t-1) h t*b)
    lo (by omega) law ⟨N,by omega,le_rfl,le_rfl,law,bad⟩ cut ⟨by omega,jm⟩ (by omega)
    tall ok checks localTest len few paid
  simp only [min_self,Nat.sub_self,zero_mul,add_zero] at need
  exact need.not_ge (Nat.add_le_add (due (by omega) law cut seven span cost) (Nat.mul_le_mul_left _ count))

def endpoint (sample : Bool) (n m : ℕ) := if sample then GradePad.right n m else n

def baseline (sample : Bool) (n m : ℕ) := if sample then GradePad.left n m else n

def Eligible (sample : Bool) (n m : ℕ) (F : Finset (Finset ℤ)) :=
  endpoint sample n m=n ∧ Counter (baseline sample n m) n F

def Front (sample : Bool) (low high m r j u cap : ℕ) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ} {v : ℕ},
    low≤N → N≤high → Legal (Ground N) F → Eligible sample N m F → Cut N F m c T →
    P∈F → 3≤P.card → P.card≤cap → (∀ S∈F,P.card≤S.card) →
    j≤v → v≤u → v≤m → Frame N m r v F c → False

/-- The pricing length l can exceed the actual cut o. A member
avoiding any fixed point still exists at length at most o. -/
def payment (f : ℕ → ℕ) (x y : ℕ) (b : Caps) := f b.z+x*b.all+(y-x)*b.early

def test (s o m t l j h ρ : ℕ) (L : ℕ → List Caps) (rs ts : List Row) (ys : List ℕ) (n : ℕ) :=
  if endpoint true n o=n then
    let q := quotes rs ts n o l j h ρ
    let Y := chargeAt ys l (t-1) h t
    let X := min Y (chargeAt ys l (t-1) h m)
    let cost := (L n).map (payment (net n (t-1) o h s (rate rs+rate ts)) X Y)
    fitsAll (baseline true n o) q n (t-1) h (cost.foldr max 0)
  else true

def Band (a high m t l : ℕ) (L : ℕ → List Caps) (o : ℕ := l) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}, a≤N → N≤high → Legal (Ground N) F → Eligible true N o F →
    Cut N F o c T → (∀ S∈F,t≤S.card) → ∀ b∈L N,b.holds F l m → False

theorem certify {s o a m t l high h ρ : ℕ} {L : ℕ → List Caps} (rs ts : List Row) (bs : List ℕ)
    (j : ℕ) (ys : List ℕ)
    (bounds : 290≤a ∧ high≤698 ∧ 2≤t ∧ 9≤j ∧ j≤l ∧ (high+1)/2≤h ∧ 7≤o ∧ s+2≤a)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) l h ρ 2 bs=true) (localTest : short rs ts j l h (t-1) ys=true)
    (globalTest : (List.range' a (high+1-a)).all (test s o m t l j h ρ L rs ts ys)=true) :
    Band a high m t l L o := by
  obtain ⟨first,top,len,u,v,height,seven,lim⟩ := bounds
  intro N F c T lo hi law bad cut least b hb caps
  have tab := List.all_eq_true.mp globalTest N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  have paid := tab
  simp only [test,ite_eq_left bad.1] at paid
  have need := force (v:=m) (D:=((L N).map (payment
    (net N (t-1) o h s (rate rs+rate ts))
    (min (chargeAt ys l (t-1) h t) (chargeAt ys l (t-1) h m)) (chargeAt ys l (t-1) h t))).foldr max 0) (by omega : 290≤N) (hi.trans top) law bad.2 cut ⟨by omega,v⟩
    (by omega) tall ok checks localTest len (emptyLayer least) (by simpa only [Nat.mul_zero,Nat.add_zero] using paid)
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
  exact Nat.add_le_add (Nat.add_le_add (due (by omega) law cut seven (by omega) caps.1)
    (Nat.mul_le_mul_left _ caps.2.1)) (Nat.mul_le_mul_left _ caps.2.2)

/-- Keep the smaller fixed-pair fee throughout the range where it holds.
Only the mass estimate uses this index. All other costs use the actual ground. -/
def adjusted (n m : ℕ) := if n≤469 then n-min 41 (21+197/m) else n

theorem tariff {N m : ℕ} (hi : N≤720) : Price N m (adjusted N m) := by
  unfold adjusted
  split
  · rename_i span
    refine ⟨hi,by omega,.inr ⟨span,?_⟩⟩
    intro u hu
    have le := Nat.mul_le_mul_left u
      (show N+20≤(N-min 41 (21+197/m)+41)+197/m by omega)
    rw [Nat.mul_add u (_+41)] at le
    have cap := (Nat.mul_le_mul_left (197/m) hu).trans (Nat.div_mul_le_self 197 m)
    rw [Nat.mul_comm (197/m) u] at cap
    omega
  exact Price.usual hi

def basic (n m r h : ℕ) (w : ℕ → ℕ) (a b : ℕ) (dense : Bool) (ys : List ℕ) (v : ℕ) :=
  let y := chargeAt ys m 2 h a
  let x := min y (chargeAt ys m 2 h v)
  let z := PrefixCost.ordinary (adjusted n m) m b
  let d := D n m
  if v=m then w z+y*n else
  let u := min z (GradeLow.ceiling (adjusted n m) m v)
  let u := if dense then min u (GradeCrowd.limit (adjusted n m) m v) else u
  if v=r then w u+y*d else
  let pay := fun l e g => w l+x*e+(y-x)*g
  if v≤b then pay u d n else
  let early := fun l e => max (pay (min u l) e 1) (pay (min (min u l) (square (adjusted n m) m v)) e n)
  max (early (R (adjusted n m) b v) (D n b)) (early (R (adjusted n m) 1 m+R (adjusted n m) (b-1) (v-1)) d)

/-- At a dense prefix the extra pair of intersections reduces the mass.
Otherwise move one layer forward and use the actual population bound. -/
def charge (n m r h : ℕ) (w : ℕ → ℕ) (a b s : ℕ) (ys : List ℕ) (v : ℕ) :=
  if 0<s ∧ 4<a ∧ 6<v ∧ v≠r ∧ v<m then
    let y := chargeAt ys m 2 h a
    let x := min y (chargeAt ys m 2 h (v+1))
    let z := min (PrefixCost.ordinary (adjusted n m) m b) (GradeLow.ceiling (adjusted n m) m v)
    let l := if v≤b then z else min z (max (R (adjusted n m) b v) (R (adjusted n m) 1 m+R (adjusted n m) (b-1) (v-1)))
    max (basic n m r h w a b true ys v)
      (w l+x*D n m+(y-x)*GradePacking.threshold n m a 4)
  else basic n m r h w a b false ys v

/-- The mass coefficient and length fee both depend on the lower
end of the current group of lengths. -/
def check (sample : Bool) (n m r j u h : ℕ) (q : List (ℕ × ℕ)) (w s : ℕ) (ys : List ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (cap<a)
  | a, b::bs =>
    let cost := peak j (u+1) (charge n m r h (net n (a-1) m h s w) a b s ys)
    decide (a≤b ∧ b≤m ∧ fitsAll (baseline sample n m) q n (a-1) h cost=true) &&
      check sample n m r j u h q w s ys cap (b+1) bs

def probe (sample : Bool) (s m r j u k h ρ cap : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  if endpoint sample n m=n then
    let q := quotes rs ts n m m k h ρ
    check sample n m r j u h q (rate rs+rate ts) s ys cap 3 bs
  else true

theorem stop (sample : Bool) {s m r j u h ρ low high k cap : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 290≤low ∧ high≤698 ∧ 4≤j ∧ r<m ∧ 7≤k ∧ k≤m ∧ (high+1)/2≤h ∧ s+2≤low)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (localTest : short rs ts k m h 2 ys=true)
    (checks : cells (rs++ts) m h ρ 2 ns=true)
    (tab : (List.range' low (high+1-low)).all (probe sample s m r j u k h ρ cap rs ts ys bs)=true) :
    Front sample low high m r j u cap := by
  intro N F c T P v lo hi law bad cut hp pt top least jv vu vm frame
  obtain ⟨start,endN,pos,rm,small,km,ht,lim⟩ := bounds
  have row := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  simp only [probe,ite_eq_left bad.1] at row
  let q := quotes rs ts N m m k h ρ
  let W := rate rs+rate ts
  have select {a} (bs : List ℕ) (ap : a≤P.card)
      (test : check sample N m r j u h q W s ys cap a bs=true) :
      ∃ i b,a≤ i ∧ i≤P.card ∧ P.card≤b ∧ b≤m ∧
        fitsAll (baseline sample N m) q N (i-1) h (peak j (u+1) (charge N m r h (net N (i-1) m h s W) i b s ys))=true := by
    induction bs generalizing a with
    | nil => simp [check] at test; omega
    | cons b bs ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
      by_cases sm : P.card≤b
      · exact ⟨a,b,le_rfl,ap,sm,test.1.2.1,test.1.2.2⟩
      obtain ⟨i,d,e,z⟩ := ih (by omega) test.2
      exact ⟨i,d,by omega,z⟩
  obtain ⟨i,b,first',ip,pb,bm,paid⟩ := select bs pt row
  let w := net N (i-1) m h s W
  have price {l} (cap : mass F≤l) : owed F N i h W≤w l :=
    due (hi.trans (by omega)) law cut (by omega) (by omega) cap
  have need (l : ℕ) := force (v:=l) (D:=peak j (u+1) (charge N m r h w i b s ys)) (by omega : 290≤N) (hi.trans endN) law bad.2 cut ⟨small,km⟩ (by omega) tall
    ok checks localTest (by omega : 2≤ i) (emptyLayer (fun S hs => ip.trans (least S hs))) (by simpa only [Nat.mul_zero,Nat.add_zero] using paid)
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
    · rename_i E
      have few := frame.1.1 (by omega)
      exact base z (by rwa [←E]) few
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

end JSP233.GradeOmit
