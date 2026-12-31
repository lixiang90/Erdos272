module

public import Erdos272.Graded.N400.GradeStairs
public import Erdos272.Graded.N400.GradeOverlap
public import Erdos272.Graded.N400.GradeFork

@[expose] public section
namespace JSP233.GradeSweep
open AnchorCompletion38 SourceBridge208 GradePacking GradeFork
open StarCompletion GradeWindow GradeMass GradeCharge
open FirstSparseCut20258 PrivatePairExistence Density41 SparseSmall39
open PrefixCharge (safe rate)
open GapCorePoint (cells short)
open RowWindow (Row)
open OffsetLine (budget)
open CenterFill (fits)
open JointWindow (chargeAt)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {N m l d h v r x y : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T P : Finset ℤ}

/-- Put the breakpoint at the first prefix with more than N members.
Then every point other than the root is missed in that prefix. -/
theorem first (law : Legal (Ground N) F) (cut : Cut N F m c T) {t : ℕ} (pos : 2≤t) (tm : t≤m)
    (least : ∀ S∈F,t≤S.card) :
    ∃ v,t≤v ∧ v≤m ∧ (before F v).card≤N ∧
      (v<m → ∀ z : ℤ,z≠c → ∃ V∈F,c∈V ∧ z∉V ∧ V.card≤v) := by
  have ex : ∃ v,t≤v ∧ (m≤v ∨ N<(before F (v+1)).card) := ⟨m,tm,.inl le_rfl⟩
  let v := Nat.find ex
  have tv : t≤v := (Nat.find_spec ex).1
  have vm : v≤m := Nat.find_min' ex ⟨tm,.inl le_rfl⟩
  refine ⟨v,tv,vm,?_,?_⟩
  · by_cases eq : v=t
    · have empty : before F v=∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro S hs
        obtain ⟨mem,sm⟩ := Finset.mem_filter.mp hs
        have := least S (Finset.mem_filter.mp mem).1
        omega
      rw [empty,Finset.card_empty]; exact Nat.zero_le _
    by_contra! many
    apply Nat.find_min ex (show v-1<v by omega)
    exact ⟨by omega,.inr (by rw [Nat.sub_add_cancel (by omega : 1≤v)]; exact many)⟩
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

/-- A closed form keeps the small integer comparisons independent of
the recursive sums for degree and binomial coefficients. -/
def R (n a b : ℕ) := a*(b*(n+41)+318)-a*(a-1)/2*b
def D (n a : ℕ) := a*(n-2)-a*(a-1)/2

theorem caps_at {u e : ℕ} (rate : Price N m e) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (pos : 2≤P.card) (small : P.card≤u) (uv : u≤v) (vm : v<m)
    (miss : ∀ z : ℤ,z≠c → ∃ V∈F,c∈V ∧ z∉V ∧ V.card≤v) :
    (mass F≤R e 1 m+R e (u-1) (v-1) ∧ (before F m).card≤D N m) ∨
    (mass F≤R e u v ∧ (before F m).card≤D N u) := by
  have sparse := cut.sparse
  have inc : before F m⊆RootPart (CrookedMembers F) c := by
    intro S h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨a,?_⟩
    obtain ⟨p,q⟩ := Finset.mem_filter.mp a
    by_contra out
    exact b.not_ge (cut.minimum S (actual_sparse_membership.mpr ⟨p,q,by omega⟩) out)
  have bound {V : Finset ℤ} {s : ℕ} (mem : V∈F) (out : c∉V) (size : V.card≤s) (sm : s≤m) :
      (before F m).card≤D N s := by
    have d := degreeBudget_closed N s (by omega) (by omega)
    rw [Nat.choose_two_right] at d
    unfold D
    exact ((Finset.card_le_card inc).trans (MixedOmitter20258.actual_degree law mem out)).trans
      ((degreeBudget_mono N size).trans (by omega))
  have good (S) (hs : S∈F) (cs : c∈S) := meets_of_mem law hs ⟨c,cs⟩
  have hit := meets_of_mem law hp (Finset.card_pos.mp (by omega))
  by_cases key : c∈P
  swap
  · refine .inr ⟨?_,bound hp key small (by omega)⟩
    unfold R
    rw [←Nat.choose_two_right]
    apply Nat.le_sub_of_add_le
    apply rate.table vm.le law (Finset.Subset.refl F) (law.1 _ hp) hit small (by omega)
    intro z hz
    obtain ⟨V,h,cv,out,sz⟩ := miss z (fun e => key (e ▸ hz))
    exact ⟨V,law.1 _ h,out,sz,good V h cv⟩
  have ht := (actual_sparse_membership.mp cut.omitter).1
  refine .inl ⟨?_,bound ht cut.misses cut.size.le le_rfl⟩
  let A := Avoiders F c
  have sub : A⊆F := Finset.filter_subset _ _
  have er (V) (h : V∈F) (cv : c∈V) : meets A (V.erase c) := by
    intro S s
    obtain ⟨z,hz⟩ := good V h cv S (sub s)
    obtain ⟨i,j⟩ := Finset.mem_inter.mp hz
    exact ⟨z,Finset.mem_inter.mpr ⟨i,Finset.mem_erase.mpr
      ⟨by rintro rfl; exact (Finset.mem_filter.mp s).2 i,j⟩⟩⟩
  have away : mass A≤R e (u-1) (v-1) := by
    unfold R
    rw [←Nat.choose_two_right]
    apply Nat.le_sub_of_add_le
    apply rate.table ((Nat.sub_le v 1).trans vm.le) law sub ((Finset.erase_subset ..).trans (law.1 _ hp))
      (er P hp key) (by rw [Finset.card_erase_of_mem key]; omega) (by omega)
    intro z hz
    obtain ⟨V,h,cv,out,sz⟩ := miss z (Finset.mem_erase.mp hz).1
    exact ⟨_,(Finset.erase_subset ..).trans (law.1 _ h),fun a => out (Finset.mem_erase.mp a).2,
      by rw [Finset.card_erase_of_mem cv]; omega,er V h cv⟩
  let f := fun S => min 5 (Defect S)
  have paid := rate.root law (Finset.filter_subset (fun S => c∈S) F)
    (law.1 _ ht) cut.misses (fun _ h => (Finset.mem_filter.mp h).2)
    (fun _ h => meets_of_mem law ht (Finset.card_pos.mp (by rw [cut.size]; omega)) _
      (Finset.mem_filter.mp h).1) cut.size.le
  change (∑ S∈F,f S)≤_
  rw [←Finset.sum_filter_add_sum_filter_not F (fun S => c∈S) f]
  exact Nat.add_le_add (by simpa [R] using paid) away

theorem caps {u : ℕ} (hi : N≤696) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hp : P∈F) (pos : 2≤P.card) (small : P.card≤u) (uv : u≤v) (vm : v<m)
    (miss : ∀ z : ℤ,z≠c → ∃ V∈F,c∈V ∧ z∉V ∧ V.card≤v) :
    (mass F≤R N 1 m+R N (u-1) (v-1) ∧ (before F m).card≤D N m) ∨
    (mass F≤R N u v ∧ (before F m).card≤D N u) :=
  caps_at (Price.usual (by omega)) law cut hp pos small uv vm miss

/-- Upper bound for the three charges at the actual breakpoint v.
The first alternative uses the cut witness for the row at the root.
In the second one the shortest member itself omits the root. -/
def cost (n m h w a b : ℕ) (ys : List ℕ) (v : ℕ) :=
  let y := chargeAt ys m 2 h a
  if v=m then w*PrefixCost.ordinary n m b+y*n else
  let u := min v b
  let x := min y (chargeAt ys m 2 h v)
  max (w*(R n 1 m+R n (u-1) (v-1))+x*D n m)
      (w*R n u v+x*D n u)+(y-x)*n

def covers (m t : ℕ) (blocks : List (ℕ × ℕ)) :=
  (List.range' t (m+1-t)).all fun s =>
    blocks.any fun (a,b) => decide (t≤a ∧ a≤s ∧ s≤b ∧ b≤m)

def probe (m h ρ : ℕ) (rs : List Row) (ys : List ℕ) (blocks : List (ℕ × ℕ)) (n : ℕ) :=
  let p := min (h-(n+1)/2) (coeff rs n m/100)
  let f := marked rs n m+budget n m*ρ
  blocks.all fun (a,b) => decide (fits n n (a-1) h p
    (f+peak a (m+1) (cost n m h (rate rs) a b ys)))

theorem stop {l r ρ t : ℕ} (rs : List Row) (ys bs : List ℕ) (blocks : List (ℕ × ℕ))
    (bounds : 400≤l ∧ r≤696 ∧ 2≤t ∧ 9≤m ∧ (r+1)/2≤h ∧ covers m t blocks=true)
    (height : h≤UniformNumeric84364.value 226) (ok : rs.all safe=true)
    (localTest : short rs [] m m h 2 ys=true) (checks : cells rs m h ρ 2 bs=true)
    (tab : (List.range' l (r+1-l)).all (probe m h ρ rs ys blocks)=true) :
    GradeRange.Stop l r m t := by
  intro N F c T lo hi law bad cut len
  obtain ⟨P,hp,pt,tm,least⟩ := GradeWeight.minimum law bad cut
  obtain ⟨v,tv,vm,few,miss⟩ := first law cut pt tm least
  have row := List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨low,high,start,large,base,cover⟩ := bounds
  obtain ⟨⟨a,b⟩,block,g⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp cover P.card (List.mem_range'_1.mpr ⟨len P hp,by omega⟩))
  change decide (t≤a ∧ a≤P.card ∧ P.card≤b ∧ b≤m)=true at g
  obtain ⟨ta,ap,pb,bm⟩ := of_decide_eq_true g
  have paid := of_decide_eq_true (List.all_eq_true.mp row (a,b) block)
  have need := force (v:=v) (D:=peak a (m+1) (cost N m h (rate rs) a b ys))
    (by omega : 400≤N) (by omega) law bad ⟨large,le_rfl⟩ (by omega) height
    (by simpa using ok : (rs++([] : List Row)).all safe=true) (by simpa using checks) localTest
    (start.trans ta) (fun V hv => ap.trans (least V hv))
    (by simpa [marked,coeff,amount] using paid)
  apply need.not_ge
  refine le_trans ?_ (beneath _ (ap.trans tv) (Nat.lt_succ_of_le vm))
  let y := chargeAt ys m 2 h a
  let x := min y (chargeAt ys m 2 h v)
  change (rate rs+0)*mass F+x*(before F m).card+(y-x)*(before F v).card≤_
  rw [Nat.add_zero]
  unfold cost
  dsimp only
  split
  · rename_i e
    have cap : mass F≤PrefixCost.ordinary N m b :=
      PrefixCost.simple law cut (by omega) hp pt pb bm (Finset.Subset.refl _)
    have xy : x≤y := min_le_left ..
    rw [show (before F m).card=(before F v).card by rw [e],
      add_assoc,←Nat.add_mul,Nat.add_sub_of_le xy]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ cap) (Nat.mul_le_mul_left _ few)
  rename_i ne
  apply Nat.add_le_add _ (Nat.mul_le_mul_left (y-x) few)
  rcases caps (by omega) law cut hp pt (le_min tv pb) (min_le_left ..)
    (lt_of_le_of_ne vm ne) (miss (lt_of_le_of_ne vm ne)) with ⟨z,d⟩|⟨z,d⟩
  · exact le_max_of_le_left (Nat.add_le_add (Nat.mul_le_mul_left _ z) (Nat.mul_le_mul_left _ d))
  exact le_max_of_le_right (Nat.add_le_add (Nat.mul_le_mul_left _ z) (Nat.mul_le_mul_left _ d))

end JSP233.GradeSweep
