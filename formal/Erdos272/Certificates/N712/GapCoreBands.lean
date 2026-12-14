module

public import Erdos272.Certificates.N724.FlankCharge
public import Erdos272.Certificates.N712.GapCorePoint

@[expose] public section
namespace JSP233.GapCoreWindow
open CrowdedWindow
open JointWindow (chargeAt)
open GapCorePoint (short local_bound cells)
open OffsetLine (special budget population)
open AnchorCompletion38 SparseSmall39
open FlankCharge (safe valid marked coeff amount rate scaled)
open Width1360Window (fits upper floorCut)
open Dual1310Window (Cross surcharge)
open PrimitiveWindow (pay)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258 Density41
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open FlankPanel (Caps ordinary flexible Estimate)
variable (M : Estimate)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem floor_bound {a r : ℕ} (ha : 200≤a) {s : ℕ} (hs : 2≤s) (small : s≤floorCut a r) :
    5000*((r-1)*s+17)≤443*a := by
  unfold floorCut at small
  have d := Nat.mul_le_mul_left (r-1) (show s≤(443*a/5000-17)/(r-1) by omega)
  have upper := Nat.mul_div_le (443*a/5000-17) (r-1)
  omega

def prices (rs ts : List Row) (b m r K : ℕ) : List (ℕ × ℕ) :=
  let row v := (v,rate M rs b (rateIndex m r v)+rate M ts b (rateIndex m r v))
  if m=r then (List.range (m-K+1)).map fun i => row (K+i) else [row m]

def Mode (N m r v K : ℕ) (F : Finset (Finset ℤ)) (c : ℤ) : Prop :=
  K≤v ∧ v≤m ∧ m≤r ∧ (v<m → Cross N F c v) ∧
  (K<v → ((CrookedMembers F).filter (fun S => S.card<v)).card≤N) ∧
  (m=r → Caps M N F (v-1) (middle m v)) ∧
  (m≠r → v=m ∧ ((CrookedMembers F).filter (fun S => S.card<r)).card≤r*N)

def Slice (m r K a b : ℕ) : Prop :=
  ∀ {N v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
    a≤N → N≤b → Legal (Ground N) F → Cut N F m c T → Mode M N m r v K F c → F.card≤B N

def Costs (rs ts : List Row) (a b m r j K h ρ : ℕ) (ys zs : List ℕ) : Prop :=
  let p := min (h-(b+1)/2) ((coeff rs b r + coeff ts b j)/100)
  let f := marked rs b r + marked ts b j + budget b r*ρ
  b≤M.ceiling ∧ b≤949 ∧ 200≤a ∧ steps ys (prices M rs ts b m r K) a b m r K h p f (floorCut a m) zs=true

instance (rs ts : List Row) (a b m r j K h ρ : ℕ) (ys zs : List ℕ) :
    Decidable (Costs M rs ts a b m r j K h ρ ys zs) := by unfold Costs; infer_instance

/-- Use the actual smallest size to choose a transversal. Its bound and
the short-member allowance depend on the same cutoff. -/
theorem chargeRows {m r a b h j K ρ : ℕ} {ys zs : List ℕ} (rs ts : List Row) (bs : List ℕ)
    (height : 500≤h) (low : 9≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) r h ρ 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 5≤K ∧ K<m) (fees : Costs M rs ts a b m r j K h ρ ys zs) :
    Slice M m r K a b := by
  classical
  intro N v F c T lo hi legal cut mode
  obtain ⟨kv,vm,mr,cross,first,mid,rare⟩ := mode
  have vr := vm.trans mr
  obtain ⟨high,upperBound,left,feesOK⟩ := fees
  have lowL := low.1.trans low.2
  by_contra! counter
  apply not_le_of_gt counter
  have long0 {S : Finset ℤ} (hs : S∈F) (two : 2≤S.card) : floorCut a m<S.card := by
    by_contra! small
    have enough := floor_bound left two small
    have := cut.sparse
    exact not_le_of_gt counter (FortyFourFamily20258.of_member (by omega) (by omega) legal hs cut.crooked (by omega))
  obtain ⟨mem,badT,_⟩ := actual_sparse_membership.mp cut.omitter
  have ct : T∈CrookedMembers F := Finset.mem_filter.mpr ⟨mem,badT⟩
  have two (S) (hs : S∈CrookedMembers F) : 2≤S.card := by
    have n : S.Nonempty := by
      by_cases eq : S=T
      · subst S; exact Finset.card_pos.mp (by rw [cut.size]; omega)
      exact (isAP_nonempty (legal.2 S (Finset.mem_filter.mp hs).1 T mem eq)).mono Finset.inter_subset_left
    by_contra small
    have pos := Finset.card_pos.mpr n
    obtain ⟨p,one⟩ := Finset.card_eq_one.mp (show S.card=1 by omega)
    exact (Finset.mem_filter.mp hs).2 (one ▸ singleton_isAP p)
  let p := min (h-(b+1)/2) ((coeff rs b r + coeff ts b j)/100)
  have hp : p+(b+1)/2≤h := by unfold p; omega
  let f := marked rs b r + marked ts b j + budget b r*ρ
  let largeF := F.filter fun S => 2≤S.card
  obtain ⟨V,hV,minimum⟩ := Finset.exists_min_image largeF Finset.card ⟨T,Finset.mem_filter.mpr ⟨mem,two _ ct⟩⟩
  obtain ⟨hVF,bigV⟩ := Finset.mem_filter.mp hV
  have smallV := (minimum T (Finset.mem_filter.mpr ⟨mem,two _ ct⟩)).trans cut.size.le
  let P := rate M rs b (rateIndex m r v)+rate M ts b (rateIndex m r v)
  let hit := decide (c∈V)
  have priceV : (v,P) ∈ prices M rs ts b m r K := by
    unfold prices
    by_cases eq : m=r
    · rw [ite_eq_left eq]
      exact List.mem_map.mpr ⟨v-K,List.mem_range.mpr (by omega),by rw [Nat.add_sub_of_le kv]⟩
    · rw [ite_eq_right eq]
      dsimp only [P]
      rw [(rare eq).1]
      exact List.mem_singleton.mpr rfl
  obtain ⟨z,t,lowV,upperV,amount⟩ := CrowdedWindow.price hit priceV (long0 hVF bigV) smallV feesOK
  have v2 : 2≤v-1 := by omega
  have caps : Caps M N F (rateIndex m r v) (cap m r t v hit) := by
    by_cases eq : m=r
    swap
    · rw [cap,ite_eq_right eq,rateIndex,ite_eq_right eq]
      exact ordinary M legal cut (hi.trans high) (by omega) vm hVF bigV upperV
    rw [cap,ite_eq_left eq,rateIndex,ite_eq_left eq]
    rcases le_total (CrossWindow.cap m t v hit) (middle m v) with sm|sm
    swap
    · rw [min_eq_right sm]; exact mid eq
    rw [min_eq_left sm]
    have flex := flexible M legal cut (hi.trans high) v2 (Nat.sub_le v 1) vm cross
    let u := if hit=true ∧ v<m then t-1 else t
    change Caps M N F (v-1) (min (t*(m-1)+1) (m+min (v-1) u*(v-1)))
    rcases le_total (t*(m-1)+1) (m+min (v-1) u*(v-1)) with lt|lt
    · rw [min_eq_left lt]
      exact ordinary M legal cut (hi.trans high) v2 (by omega) hVF bigV upperV
    rw [min_eq_right lt]
    rcases le_total (v-1) u with le|le
    · rw [min_eq_left le]
      exact flex.1
    rw [min_eq_right le]
    unfold u
    split
    · next yes =>
      have hc : c∈V := of_decide_eq_true yes.1
      exact FlankPanel.crossed M legal cut (hi.trans high) v2 (Nat.sub_le v 1) vm (cross yes.2)
        hVF ⟨c,hc⟩ (by rw [Finset.card_erase_of_mem hc]; omega)
    · exact flex.2 hVF bigV upperV
  have long {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : z<S.card :=
    lowV.trans_le (minimum S (Finset.mem_filter.mpr ⟨hs,big⟩))
  let Y := chargeAt ys r K h (z+1)
  let X := chargeAt ys r K h (max (z+1) v)
  let W := (CrowdedWindow.count m r t hit-1)*b
  have charge (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) :
      h*A.card+p*(StepAP F 1).card ≤ (∑ S∈A,(Pool S).card)+f+cap m r t v hit*P+b*Y+W*X := by
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have safeRows := ok
    simp only [List.all_append,Bool.and_eq_true] at safeRows
    have credit := scaled M (A:=C) legal hi lowL ((Finset.filter_subset _ _).trans inside)
      caps (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.1
    have extra := scaled M (A:=C) legal hi low.1 ((Finset.filter_subset _ _).trans inside)
      caps (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.2
    let E := A.filter fun S => S.card<r
    have bound : E.card≤CrowdedWindow.count m r t hit*b := by
      by_cases eq : m=r
      swap
      · rw [CrowdedWindow.count,ite_eq_right eq]
        exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans
          ((rare eq).2.trans (Nat.mul_le_mul_left r hi))
      rw [CrowdedWindow.count,ite_eq_left eq]
      have incl : E ⊆ RootPart (CrookedMembers F) c := by
        intro S hs
        obtain ⟨inA,shorter⟩ := Finset.mem_filter.mp hs
        obtain ⟨inF,bad⟩ := Finset.mem_filter.mp (sub inA)
        have sparse := cut.sparse
        have elem : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨inF,bad,by omega⟩
        exact Finset.mem_filter.mpr ⟨sub inA,by by_contra miss; have := cut.minimum S elem miss; omega⟩
      apply le_trans (Finset.card_le_card incl)
      have sparse := cut.sparse
      have degree {D : Finset ℤ} (hd : D∈F) (miss : c∉D) (large : 2≤D.card) (small : D.card≤m) :
          (RootPart (CrookedMembers F) c).card≤D.card*b := by
        have hdg := MixedOmitter20258.actual_degree legal hd miss
        have standard := degreeBudget_closed N D.card (by omega) (by omega)
        exact hdg.trans ((by omega : DegreeBudget N D.card≤D.card*(N-2)).trans
          (Nat.mul_le_mul_left _ (by omega)))
      unfold CrossWindow.count hit
      split
      · exact (degree mem cut.misses (by rw [cut.size]; omega) cut.size.le).trans
          (Nat.mul_le_mul_right _ cut.size.le)
      · next no =>
        have miss : c∉V := fun hc => no (decide_eq_true hc)
        exact (degree hVF miss bigV smallV).trans (Nat.mul_le_mul_right _ upperV)
    have pos : 1≤CrowdedWindow.count m r t hit := by unfold CrowdedWindow.count CrossWindow.count; split_ifs <;> omega
    have due := surcharge (X:=X) (h:=Y) (D:=(A.filter (fun S => S.card<v)).card) pos bound (by
      rcases kv.eq_or_lt with eq|lt
      · right
        dsimp only [X,Y]
        rcases le_total v (z+1) with le|le
        · rw [max_eq_left le]
        rw [max_eq_right le,chargeAt,ite_eq_left eq.ge,chargeAt,ite_eq_left (le.trans eq.ge)]
      exact .inl ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans ((first lt).trans hi)))
    have each (S) (hs : S∈A) : h≤(Pool S).card+(if special r S then ρ else 0)+(if S.card≤225 then pay rs r (MaxAPSize S) (Defect S)+pay ts j (MaxAPSize S) (Defect S) else 0)
        +(if S.card<r then min Y X else 0)+(if S.card<v then Y-min Y X else 0) := by
      have bad := (Finset.mem_filter.mp (sub hs)).2
      by_cases top : S.card≤225
      · rw [ite_eq_left top]
        have small := long (inside hs) (two S (sub hs))
        have base := local_bound (v:=z+1) (by omega : N≤2^18) (legal.1 S (inside hs)) small (valid ok) low.2 (by omega) (two S (sub hs)) top bad checks localTest
        dsimp only [Y]
        by_cases earlier : S.card<v
        · rw [ite_eq_left earlier,ite_eq_left (earlier.trans_le vr)]
          rw [ite_eq_left (earlier.trans_le vr)] at base
          omega
        have up : max (z+1) v≤S.card := by omega
        have localFee := local_bound (by omega : N≤2^18) (legal.1 S (inside hs)) up (valid ok) low.2 (by omega) (two S (sub hs)) top bad checks localTest
        rw [ite_eq_right earlier]
        dsimp only [X]
        split_ifs at localFee base ⊢ <;> omega
      · exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (legal.1 S (inside hs))
          bad (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
    let D := A.filter (fun S => special r S)
    have subD : D⊆F := (Finset.filter_subset _ _).trans inside
    have lawD : Legal (Ground b) D := by
      refine ⟨?_,fun S hs U hu => legal.2 S (subD hs) U (subD hu)⟩
      intro S hs x hx
      obtain ⟨left,right⟩ := (mem_ground N x).mp (legal.1 S (subD hs) hx)
      exact (mem_ground b x).mpr ⟨left,right.trans (by exact_mod_cast hi)⟩
    have rareBill := Nat.mul_le_mul_right ρ (population (l:=r) lawD (by omega)
      (fun _ h => (Finset.mem_filter.mp h).2))
    dsimp only [D] at rareBill
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
      ←Finset.sum_filter,←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,
      Finset.sum_const,smul_eq_mul] at sum
    rw [Finset.sum_add_distrib] at sum
    dsimp only [C] at credit extra
    dsimp only [f,P,W]
    rw [Nat.mul_add (cap m r t v hit)]
    dsimp only [E] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(b+1)/2) ((coeff rs b r + coeff ts b j)/100))
    have floor := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (coeff rs b r + coeff ts b j) 100)
    rw [Nat.mul_comm _ 100,Nat.mul_assoc,Nat.add_mul (coeff rs b r)] at floor
    dsimp only [p]
    unfold marked
    omega
  apply upper lo hi (by omega) legal amount long hp
  intro A sub
  dsimp only [CrowdedWindow.cost]
  have q := charge A sub
  dsimp only [X,Y,p,f,W] at q
  omega

def tests (X : Estimate) (rs ts : List Row) (j m r K h ρ : ℕ) (ys zs : List ℕ) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=b+1)
  | a, n::ns =>
    decide (Costs X rs ts a n m r j K h ρ ys zs) && tests X rs ts j m r K h ρ ys zs b (n+1) ns

theorem splitCrowded {M : Estimate} {rs ts : List Row} {j m r K h ρ a b : ℕ} {ys zs : List ℕ} (d : ℕ) (ns ms : List ℕ)
    (left : tests M rs ts j m r K h ρ ys zs d a ns=true)
    (right : tests M rs ts j m r K h ρ ys zs b (d+1) ms=true) :
    tests M rs ts j m r K h ρ ys zs b a (ns++ms)=true := by
  induction ns generalizing a with
  | nil =>
    have eq : a=d+1 := of_decide_eq_true left
    rw [eq,List.nil_append]
    exact right
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true] at left
    simp only [List.cons_append,tests,Bool.and_eq_true]
    exact ⟨left.1,ih left.2⟩

theorem slices {m r a b h ρ : ℕ} (rs ts : List Row) (bs : List ℕ) (j K : ℕ) (ys zs ns : List ℕ)
    (height : 500≤h) (low : 9≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) r h ρ 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 5≤K ∧ K<m) (fees : tests M rs ts j m r K h ρ ys zs b a ns=true) : Slice M m r K a b := by
  induction ns generalizing a with
  | nil =>
    have empty : a=b+1 := of_decide_eq_true fees
    intro N v F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro N v F c T lo hi legal cut mode
    rcases le_or_gt N n with small|large
    · exact chargeRows M rs ts bs height low tall ok checks localTest bounds fees.1 lo small legal cut mode
    · exact ih fees.2 (by omega) hi legal cut mode

theorem combine {m K a b : ℕ} (base : 5≤K) (km : K<m) (high : b≤M.ceiling)
    (normal : Slice M m m K a b) (more : Slice M m (m+1) (m-1) a b) :
    FiniteCuts19227.Band m m a b := by
  intro i il ir N F c T lo hi legal cut
  have eq : i=m := by omega
  subst i
  rcases FlankPanel.threshold M legal cut (hi.trans high) base km with ⟨v,kv,vm,cr,first,cap⟩|⟨few,last⟩
  · exact normal lo hi legal cut (v:=v) ⟨kv,vm,le_rfl,cr,first,fun _ => cap,fun h => (h rfl).elim⟩
  apply more lo hi legal cut (v:=m)
  refine ⟨by omega,le_rfl,by omega,fun h => (lt_irrefl _ h).elim,fun _ => few,by omega,fun _ => ⟨rfl,?_⟩⟩
  have part : (CrookedMembers F).filter (fun S => S.card<m+1) ⊆
      (CrookedMembers F).filter (fun S => S.card<m) ∪ (CrookedMembers F).filter (fun S => S.card=m) := by
    intro S hs
    simp only [Finset.mem_filter,Finset.mem_union] at hs ⊢
    rcases hs with ⟨h,l⟩
    exact (lt_or_eq_of_le (Nat.le_of_lt_succ l)).imp (fun x => ⟨h,x⟩) (fun x => ⟨h,x⟩)
  apply (Finset.card_le_card part).trans
  apply (Finset.card_union_le _ _).trans
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms combine
#print axioms slices
end JSP233.GapCoreWindow
