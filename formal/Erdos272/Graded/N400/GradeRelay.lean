module

public import Erdos272.Graded.N400.GradeLow
public import Erdos272.Graded.N400.GradePair
public import Erdos272.Graded.N400.GradeSweep
public import Erdos272.Graded.N400.GradeDensePrefix
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeRelay
open StarCompletion GradeWindow GradeMass GradeCharge
open GradeBlock (dense_prefix proper)
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open PrefixCharge (rate safe)
open OffsetLine (budget)
open GapCorePoint (short cells)
open RowWindow (Row)
open CenterFill (fits)
open JointWindow (chargeAt)
open GradeSweep (R D)
open GradeFork (peak beneath)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

variable {N m v r j h ρ u : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}
variable {ys : List ℕ}

/-- Two earlier crooked members yield a square of side v-2 after
erasing the root. If the two transversals overlap in j points, the
extra cost of the common rows is absorbed by j*(v-3-j). -/
def square (n m v : ℕ) := R n 1 m+(v-2)*((v-2)*(n+41)+318)

def Miss (F : Finset (Finset ℤ)) (c : ℤ) (v : ℕ) :=
  ∀ z : ℤ,z≠c → ∃ V∈F,c∈V ∧ z∉V ∧ V.card≤v

private theorem earlier_at {w : ℕ} (tar : Price N m w) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 4≤v) (vm : v<m) (miss : Miss F c v) (many : 1<(before F v).card) :
    mass F≤square w m v := by
  have sparse := cut.sparse
  obtain ⟨P,hp,Q,hq,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨p,sp⟩ := Finset.mem_filter.mp hp
  obtain ⟨q,sq⟩ := Finset.mem_filter.mp hq
  have root {V} (h : V∈CrookedMembers F) (sm : V.card<v) : c∈V := by
    obtain ⟨i,j⟩ := Finset.mem_filter.mp h
    by_contra no
    have := cut.minimum V (actual_sparse_membership.mpr ⟨i,j,by omega⟩) no
    omega
  have cp := root p sp
  have cq := root q sq
  have ep := (Finset.mem_filter.mp p).1
  have eq := (Finset.mem_filter.mp q).1
  let D := Avoiders F c
  have subD : D⊆F := Finset.filter_subset _ _
  have leg : Legal (Ground N) D :=
    ⟨fun S h => law.1 S (subD h),fun S h V v => law.2 S (subD h) V (subD v)⟩
  have hit (V) (hv : V∈F) (cv : c∈V) : meets D (V.erase c) := by
    intro S hs
    obtain ⟨y,hy⟩ := meets_of_mem law hv ⟨c,cv⟩ S (subD hs)
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp hs).2 i,j⟩⟩⟩
  have er (V) (hv : V∈F) : V.erase c⊆Ground N := (Finset.erase_subset ..).trans (law.1 V hv)
  have paid : mass F≤rows w 1 m+mass D := by
    let f := fun S => min 5 (Defect S)
    have ht := (actual_sparse_membership.mp cut.omitter).1
    have cost := tar.root law (Finset.filter_subset (fun S => c∈S) F)
      (law.1 _ ht) cut.misses (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun _ hs => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
        (Finset.mem_filter.mp hs).1) cut.size.le
    change (∑ S∈F,f S)≤_
    rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
    apply Nat.add_le_add _ le_rfl
    simpa only [rows, Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.zero_mul,Nat.one_mul,
      Nat.sub_zero] using cost
  let j := (P.erase c∩Q.erase c).card
  have sm : j<v-2 := by
    have lt := proper law p q ne
    unfold j
    rw [show P.erase c∩Q.erase c=(P∩Q).erase c by ext; simp; tauto,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨cp,cq⟩)]
    omega
  have price : mass D≤joint w (v-1) (v-2) (v-2) j := by
    apply tar.split ((Nat.sub_le v 1).trans vm.le) ((Nat.sub_le v 2).trans vm.le) leg (er P ep) (er Q eq) (hit P ep cp) (hit Q eq cq)
      (by rw [Finset.card_erase_of_mem cp]; omega)
      (by rw [Finset.card_erase_of_mem cq]; omega) (by omega)
    intro z hz
    obtain ⟨V,h,cv,no,sz⟩ := miss z (Finset.mem_erase.mp (Finset.mem_inter.mp hz).1).1
    exact ⟨_,er V h,fun e => no (Finset.mem_erase.mp e).2,
      by rw [Finset.card_erase_of_mem cv]; omega,hit V h cv⟩
  apply paid.trans
  unfold square
  refine Nat.add_le_add (by simp [R,rows]) (price.trans ?_)
  unfold joint rows
  refine (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)).trans ?_
  let y := v-2-j
  have e : v-2=j+y := by omega
  change j*((v-1)*(w+41)+318)+y*(y*(w+41)+318)≤_
  rw [show v-1=j+y+1 by omega,e]
  nlinarith only [Nat.mul_le_mul_left (j*(w+41)) (show 1≤y by omega)]

private theorem earlier (hi : N≤696) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 4≤v) (vm : v<m) (miss : Miss F c v) (many : 1<(before F v).card) :
    mass F≤square N m v :=
  earlier_at (Price.usual (by omega)) law cut pos vm miss many

def Frame (n m r v : ℕ) (F : Finset (Finset ℤ)) (c : ℤ) :=
  GradeLow.Frame n m r v F ∧ (v<m → Miss F c v) ∧ (v<m → n<(before F (v+1)).card)

theorem first (hi : N≤698) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (pos : 4≤r) (rm : r≤m) : ∃ v,r≤v ∧ v≤m ∧ Frame N m r v F c := by
  have ex : ∃ v,r≤v ∧ (m≤v ∨ N<(before F (v+1)).card) := ⟨m,rm,.inl le_rfl⟩
  let v := Nat.find ex
  have rv : r≤v := (Nat.find_spec ex).1
  refine ⟨v,rv,Nat.find_min' ex ⟨rm,.inl le_rfl⟩,⟨?_,?_⟩,?_,fun lt => (Nat.find_spec ex).2.resolve_left (not_le.mpr lt)⟩
  · intro ne
    by_contra! many
    apply Nat.find_min ex (show v-1<v by omega)
    exact ⟨by omega,.inr (by rw [Nat.sub_add_cancel (by omega : 1≤v)]; exact many)⟩
  · intro vm
    have z := dense_prefix (by omega) law cut v (by omega) vm
      ((Nat.find_spec ex).2.resolve_left (not_le.mpr vm))
    unfold GradeLow.ceiling
    omega
  intro small z ne
  have root (V) (h : V∈before F (v+1)) : c∈V := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    obtain ⟨p,q⟩ := Finset.mem_filter.mp a
    by_contra miss
    have := cut.minimum V (actual_sparse_membership.mpr ⟨p,q,by have := cut.sparse; omega⟩) miss
    omega
  have many := (Nat.find_spec ex).2.resolve_left (not_le.mpr small)
  have cap := GradePacking.skip law (A:=before F (v+1)) (Finset.filter_subset _ _) root ne
  by_contra! no
  have all (V) (h : V∈before F (v+1)) : z∈V := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    by_contra miss
    exact (Nat.le_of_lt_succ b).not_gt (no V (Finset.mem_filter.mp a).1 (root V h) miss)
  rw [Finset.filter_true_of_mem all] at cap
  exact many.not_ge cap

/-- At a genuine breakpoint, the early prefix costs either one
surcharge or at most N surcharges accompanied by the square bound.
If the shortest member omits the root we can instead lower the degree. -/
def spend (n m r h w a b : ℕ) (ys : List ℕ) (v : ℕ) :=
  let y := chargeAt ys m 2 h a
  let x := min y (chargeAt ys m 2 h v)
  let z := PrefixCost.ordinary n m b
  let d := D n m
  if v=m then w*z+y*n else
  let u := min z (GradeLow.ceiling n m v)
  if v=r then w*u+y*d else
  let pay := fun l e g => w*l+x*e+(y-x)*g
  if v≤b then pay u d n else
  let early := fun l e => max (pay (min u l) e 1) (pay (min (min u l) (square n m v)) e n)
  max (early (R n b v) (D n b)) (early (R n 1 m+R n (b-1) (v-1)) d)

def check (n m r j u h p f w : ℕ) (ys : List ℕ) (cap : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (cap<a)
  | a, b::bs => decide (a≤b ∧ b≤m ∧ fits n n (a-1) h p
      (f+peak j (u+1) (spend n m r h w a b ys))) && check n m r j u h p f w ys cap (b+1) bs

def probe (m r j u k h ρ cap : ℕ) (rs ts : List Row) (ys bs : List ℕ) (n : ℕ) :=
  let p := min (h-(n+1)/2) ((coeff rs n m+coeff ts n k)/100)
  let f := marked rs n m+marked ts n k+budget n m*ρ
  check n m r j u h p f (rate rs+rate ts) ys cap 3 bs

def Stop (low high m r j u cap : ℕ) : Prop :=
  ∀ {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ} {v : ℕ},
    low≤N → N≤high → Legal (Ground N) F → B N<F.card → Cut N F m c T →
    P∈F → 3≤P.card → P.card≤cap → (∀ S∈F,P.card≤S.card) →
    j≤v → v≤u → v≤m → Frame N m r v F c → False

theorem stop {low high k cap : ℕ} (rs ts : List Row) (ys bs ns : List ℕ)
    (bounds : 400≤low ∧ high≤696 ∧ 4≤j ∧ r<m ∧ 9≤k ∧ k≤m ∧ (high+1)/2≤h)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (localTest : short rs ts k m h 2 ys=true)
    (checks : cells (rs++ts) m h ρ 2 ns=true)
    (tab : (List.range' low (high+1-low)).all (probe m r j u k h ρ cap rs ts ys bs)=true) :
    Stop low high m r j u cap := by
  intro N F c T P v lo hi law bad cut hp pt top least jv vu vm frame
  obtain ⟨start,endN,pos,rm,small,km,ht⟩ := bounds
  have row := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  let p := min (h-(N+1)/2) ((coeff rs N m+coeff ts N k)/100)
  let f := marked rs N m+marked ts N k+budget N m*ρ
  let w := rate rs+rate ts
  have select {a} (bs : List ℕ) (ap : a≤P.card)
      (test : check N m r j u h p f w ys cap a bs=true) :
      ∃ i b,a≤ i ∧ i≤P.card ∧ P.card≤b ∧ b≤m ∧
        fits N N (i-1) h p (f+peak j (u+1) (spend N m r h w i b ys)) := by
    induction bs generalizing a with
    | nil => simp [check] at test; omega
    | cons b bs ih =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at test
      by_cases sm : P.card≤b
      · exact ⟨a,b,le_rfl,ap,sm,test.1.2.1,test.1.2.2⟩
      obtain ⟨i,d,e,z⟩ := ih (by omega) test.2
      exact ⟨i,d,by omega,z⟩
  obtain ⟨i,b,first',ip,pb,bm,paid⟩ := select bs pt row
  have need := force (v:=v) (by omega : 400≤N) (by omega) law bad ⟨small,km⟩ (by omega) tall
    ok checks localTest (by omega : 2≤ i) (fun S hs => ip.trans (least S hs)) paid
  apply need.not_ge
  refine le_trans ?_ (beneath _ jv (Nat.lt_succ_of_le vu))
  have z : mass F≤PrefixCost.ordinary N m b :=
    PrefixCost.simple law cut (by omega) hp (by omega) pb bm (Finset.Subset.refl _)
  have d : (before F m).card≤GradeSweep.D N m := by
    have := cut.sparse
    have e := degreeBudget_closed N m (by omega) (by omega)
    rw [Nat.choose_two_right] at e
    exact (GradeWeight.rooted law cut (Finset.Subset.refl _)).trans (by unfold GradeSweep.D; omega)
  let y := chargeAt ys m 2 h i
  let x := min y (chargeAt ys m 2 h v)
  have xy : x≤y := min_le_left ..
  have base {l e} (hl : mass F≤l) (he : (before F m).card≤e) (hg : (before F v).card≤e) :
      w*mass F+x*(before F m).card+(y-x)*(before F v).card≤w*l+y*e := by
    have eq : w*l+y*e=w*l+x*e+(y-x)*e := by
      rw [add_assoc,←Nat.add_mul,Nat.add_sub_of_le xy]
    rw [eq]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ he))
      (Nat.mul_le_mul_left _ hg)
  have pay {l e g} (hl : mass F≤l) (he : (before F m).card≤e) (hg : (before F v).card≤g) :
      w*mass F+x*(before F m).card+(y-x)*(before F v).card≤w*l+x*e+(y-x)*g :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul_left _ he))
      (Nat.mul_le_mul_left _ hg)
  unfold spend
  dsimp only
  split
  · rename_i E
    have few := frame.1.1 (by omega)
    exact base z (by rwa [←E]) few
  have lt : v<m := by omega
  have cap := le_min z (frame.1.2 lt)
  split
  · apply base cap d
    apply le_trans _ d
    apply Finset.card_le_card
    intro S hs
    obtain ⟨i,q⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨i,q.trans_le vm⟩
  have few := frame.1.1 (by omega)
  split
  · exact pay cap d few
  have cases' {l e} (hl : mass F≤l) (he : (before F m).card≤e) :
      w*mass F+x*(before F m).card+(y-x)*(before F v).card≤
        max (w*l+x*e+(y-x)*1) (w*min l (square N m v)+x*e+(y-x)*N) := by
    by_cases early : (before F v).card≤1
    · exact le_max_of_le_left (pay hl he early)
    have sq := earlier (hi.trans endN) law cut (by omega) lt (frame.2.1 lt) (by omega)
    exact le_max_of_le_right (pay (le_min hl sq) he few)
  rcases GradeSweep.caps (hi.trans endN) law cut hp (by omega) pb (by omega) lt (frame.2.1 lt)
      with ⟨root,_⟩|⟨other,save⟩
  · exact le_max_of_le_right (cases' (le_min cap root) d)
  exact le_max_of_le_left (cases' (le_min cap other) save)

theorem shortest (lo : 400≤N) (hi : N≤698) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (high : m≤23) :
    ∃ P∈F,3≤P.card ∧ ∀ S∈F,P.card≤S.card := by
  obtain ⟨P,hp,_,_,least⟩ := GradeWeight.minimum law bad cut
  have top : m<GradeLayers.ceiling N := by
    unfold GradeLayers.ceiling lastSize cutoff
    split_ifs <;> omega
  have := GradePair.minimum lo (by omega) law bad cut top P hp
  exact ⟨P,hp,by split at this <;> omega,least⟩

theorem start (lo : 400≤N) (hi : N≤696) (law : Legal (Ground N) F) (bad : B N<F.card)
    (cut : Cut N F m c T) (low : 6≤m) (high : m≤20) :
    ∃ P∈F,3≤P.card ∧ (∀ S∈F,P.card≤S.card) ∧ ∃ v,6≤v ∧ v≤m ∧ Frame N m 6 v F c := by
  obtain ⟨P,hp,len,least⟩ := shortest lo (by omega) law bad cut (by omega)
  exact ⟨P,hp,len,least,first (by omega) law cut (by decide) low⟩

end JSP233.GradeRelay
