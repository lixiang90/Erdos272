module

public import Erdos272.Certificates.N699.CenterBands
public import Erdos272.Graded.N400.GradeCharge

@[expose] public section
namespace JSP233.GradeBands
open ShortPanel (latest)
open CrowdedWindow (middle)
open JointWindow (chargeAt)
open GapCorePoint (short local_bound cells)
open OffsetLine (special budget population)
open AnchorCompletion38 SparseSmall39
open GradeCharge (marked coeff amount scaled)
open CenterBands (premium)
open PrefixCharge (safe valid rate Five)
open Width1360Window (floorCut)
open CenterFill (fits upper)
open OutsideBands (debit)
open Dual1310Window (Cross)
open PrimitiveWindow (pay)
open APClasses88404 StarCompletion PrivatePairExistence SourceBridge208 FirstSparseCut20258 Density41
open PopulationRanges20258 PopulationBands20258 IntrinsicTriples208
open RowWindow (Row)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem floor_bound {a r : ℕ} (ha : 200≤a) {s : ℕ} (hs : 2≤s) (small : s≤floorCut a r) :
    5000*((r-1)*s+17)≤443*a := by
  unfold floorCut at small
  have d := Nat.mul_le_mul_left (r-1) (show s≤(443*a/5000-17)/(r-1) by omega)
  have upper := Nat.mul_div_le (443*a/5000-17) (r-1)
  omega

/-- A different certificate may be used for each range of the second cutoff v.
When r > m, the incidence argument has already bounded the exceptional layer. -/
def Panel (m r K a b : ℕ) (vs : List ℕ) : Prop :=
  ∀ {N v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
    a ≤ N → N ≤ b → Legal (Ground N) F → Cut N F m c T →
    GapCoreWindow.Mode latest N m r v K F c → v ∈ vs →
    (m ≠ r → ((CrookedMembers F).filter (fun S => S.card < r)).card ≤ 2*N+1) → F.card ≤ B N

def rest (b m r t : ℕ) (hit : Bool) :=
  (if m=r then DegreeBudget b (CrowdedWindow.count m r t hit) else 2*b+1) - b

/-- A partial test may stop at a prescribed minimum length. In the sparse
case there need not be a crowded layer at m, so only use the transversal. -/
def bill (q b m r t v : ℕ) (hit : Bool) :=
  if q<m ∧ v=m then PrefixCost.ordinary b m t else debit b m r t v hit

def Through (q m r K a b : ℕ) (vs : List ℕ) : Prop :=
  ∀ {N v : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ},
    a ≤ N → N ≤ b → Legal (Ground N) F → Cut N F m c T →
    (GapCoreWindow.Mode latest N m r v K F c ∨
      q<m ∧ v=m ∧ m=r ∧ ((CrookedMembers F).filter (fun S => S.card<m)).card≤N) →
    v ∈ vs → (m ≠ r → ((CrookedMembers F).filter (fun S => S.card < r)).card ≤ 2*N+1) →
    (∃ S∈F, 2≤S.card ∧ S.card≤q) → F.card ≤ B N

def cost (q : ℕ) (ys : List ℕ) (b m r K h z t v P : ℕ) (hit : Bool) :=
  bill q b m r t v hit*P + b*chargeAt ys r K h (z+1) +
    rest b m r t hit*chargeAt ys r K h (max (z+1) v)

def steps (q : ℕ) (ys vs : List ℕ) (P a b m r K h p f : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (q ≤ i)
  | i, t::ts => decide (t ≤ m) &&
    vs.all (fun v => [true,false].all fun hit =>
      decide (fits a b i h p (f+cost q ys b m r K h i t v P hit))) &&
    steps q ys vs P a b m r K h p f t ts

theorem price {ys ts vs : List ℕ} {a b m r K h p f P v s i q : ℕ}
    (hit : Bool) (row : v ∈ vs) (small : i<s) (sr : s≤q)
    (ok : steps q ys vs P a b m r K h p f i ts=true) :
    ∃ z t, z<s ∧ s≤t ∧ t≤m ∧ fits a b z h p (f+cost q ys b m r K h z t v P hit) := by
  induction ts generalizing i with
  | nil => simp only [steps, decide_eq_true_eq] at ok; omega
  | cons t ts ih =>
    simp only [steps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    by_cases st : s≤t
    · exact ⟨i,t,small,st,ok.1.1,ok.1.2 v row hit (by cases hit <;> simp)⟩
    exact ih (by omega) ok.2

def Costs (q : ℕ) (rs ts : List Row) (a b m r j K h ρ : ℕ) (ys zs vs : List ℕ) : Prop :=
  let p := min (h-(b+1)/2) ((coeff rs b r + coeff ts b j)/100)
  let f := marked rs b r + marked ts b j + budget b r*ρ
  a=b ∧ b≤720 ∧ b≤949 ∧ 200≤a ∧ steps q ys vs (rate rs+rate ts) a b m r K h p f (floorCut a m) zs=true

instance (q : ℕ) (rs ts : List Row) (a b m r j K h ρ : ℕ) (ys zs vs : List ℕ) :
    Decidable (Costs q rs ts a b m r j K h ρ ys zs vs) := by unfold Costs; infer_instance

/-- Use the actual smallest size to choose a transversal. Its bound and
the short-member allowance depend on the same cutoff. -/
theorem chargeRows {q m r a b h j K ρ : ℕ} {ys zs vs : List ℕ} (rs ts : List Row) (bs : List ℕ)
    (height : 500≤h) (low : 9≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) r h ρ 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 5≤K ∧ K<m) (fees : Costs q rs ts a b m r j K h ρ ys zs vs) :
    Through q m r K a b vs := by
  classical
  intro N v F c T lo hi legal cut mode row smallLayer hitQ
  have base : K≤v ∧ v≤m ∧ m≤r ∧ (v<m → Cross N F c v) ∧
      (K<v → ((CrookedMembers F).filter (fun S => S.card<v)).card≤N) := by
    rcases mode with ⟨kv,vm,mr,cross,first,_⟩|⟨_,rfl,rfl,few⟩
    · exact ⟨kv,vm,mr,cross,first⟩
    · exact ⟨bounds.2.le,le_rfl,le_rfl,by simp,fun _ => few⟩
  obtain ⟨kv,vm,mr,cross,first⟩ := base
  have vr := vm.trans mr
  obtain ⟨ab,high,upperBound,left,feesOK⟩ := fees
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
  obtain ⟨U,hU,u2,uq⟩ := hitQ
  have smallV := (minimum U (Finset.mem_filter.mpr ⟨hU,u2⟩)).trans uq
  let P := rate rs+rate ts
  let hit := decide (c∈V)
  obtain ⟨z,t,lowV,upperV,tm,amount⟩ := price hit row (long0 hVF bigV) smallV feesOK
  have caps : Five F (bill q b m r t v hit) := by
    have le : N≤720 := hi.trans high
    have same : b=N := by omega
    intro A sub
    rw [same]
    have easy := PrefixCost.simple legal cut le hVF bigV upperV tm sub
    unfold bill
    split
    · exact easy
    next normal =>
      have usual := mode.resolve_right (fun h => normal ⟨h.1,h.2.1⟩)
      have mid := usual.2.2.2.2.2.1
      have baseline : (∑ S∈A,min 5 (Defect S))≤PrefixBands.debit N m r t v hit := by
        unfold PrefixBands.debit
        dsimp only
        split
        swap
        · exact easy
        next eq =>
          have joint := le_min easy (mid eq A sub 5 (by decide))
          split
          swap
          · exact joint
          next lt =>
            refine le_min joint ?_
            apply PrefixCost.cross legal cut le (by omega) (cross lt) hVF
              (Finset.card_pos.mp (by omega)) _ _ sub
            · split
              · next h =>
                have hc : c∈V := of_decide_eq_true h
                rw [Finset.card_erase_of_mem hc];omega
              · exact (Finset.card_erase_le ..).trans upperV
            · have := cut.sparse
              split <;> omega
      unfold debit
      dsimp only
      split
      · next extra =>
        have out : c∉V := of_decide_eq_false extra.2.2
        have best := OutsideHit.outside latest legal le (by omega) (cross extra.1)
          hVF (Finset.card_pos.mp (by omega)) out (upperV.trans_lt extra.2.1)
        exact le_min baseline (best A sub 5 (by decide))
      · exact baseline
  have long {S : Finset ℤ} (hs : S∈F) (big : 2≤S.card) : z<S.card :=
    lowV.trans_le (minimum S (Finset.mem_filter.mpr ⟨hs,big⟩))
  let Y := chargeAt ys r K h (z+1)
  let X := chargeAt ys r K h (max (z+1) v)
  let W := rest b m r t hit
  have charge (A : Finset (Finset ℤ)) (sub : A⊆CrookedMembers F) :
      h*A.card+p*(StepAP F 1).card ≤ (∑ S∈A,(Pool S).card)+f+bill q b m r t v hit*P+b*Y+W*X := by
    let C := A.filter fun S => S.card≤225
    have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
    have safeRows := ok
    simp only [List.all_append,Bool.and_eq_true] at safeRows
    have credit := scaled (A:=C) legal hi lowL ((Finset.filter_subset _ _).trans inside)
      caps (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.1
    have extra := scaled (A:=C) legal hi low.1 ((Finset.filter_subset _ _).trans inside)
      caps (fun S hs => (Finset.mem_filter.mp hs).2) safeRows.2
    let E := A.filter fun S => S.card<r
    have bound : E.card≤b+W := by
      unfold W rest
      suffices h : E.card≤(if m=r then DegreeBudget b (CrowdedWindow.count m r t hit) else 2*b+1) by omega
      by_cases eq : m=r
      swap
      · rw [ite_eq_right eq]
        exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans
          ((smallLayer eq).trans (by omega))
      rw [ite_eq_left eq,CrowdedWindow.count,ite_eq_left eq]
      have incl : E ⊆ RootPart (CrookedMembers F) c := by
        intro S hs
        obtain ⟨inA,shorter⟩ := Finset.mem_filter.mp hs
        obtain ⟨inF,bad⟩ := Finset.mem_filter.mp (sub inA)
        have sparse := cut.sparse
        have elem : S∈SparseCrooked N 12 F := actual_sparse_membership.mpr ⟨inF,bad,by omega⟩
        exact Finset.mem_filter.mpr ⟨sub inA,by by_contra miss; have := cut.minimum S elem miss; omega⟩
      apply le_trans (Finset.card_le_card incl)
      have degree {u : ℕ} {D : Finset ℤ} (hd : D∈F) (miss : c∉D) (small : D.card≤u) :
          (RootPart (CrookedMembers F) c).card≤DegreeBudget b u := by
        rw [show b=N by omega]
        apply (MixedOmitter20258.actual_degree legal hd miss).trans
        exact Finset.sum_le_sum_of_subset (Finset.range_mono small)
      unfold CrossWindow.count hit
      split
      · exact degree mem cut.misses cut.size.le
      · next no =>
        exact degree hVF (fun hc => no (decide_eq_true hc)) upperV
    have due := premium (X:=X) (h:=Y) (D:=(A.filter (fun S => S.card<v)).card) bound (by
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
    rw [Nat.mul_add (bill q b m r t v hit)]
    dsimp only [E,W] at due
    have hc := Nat.mul_le_mul_right (StepAP F 1).card (min_le_right (h-(b+1)/2) ((coeff rs b r + coeff ts b j)/100))
    have floor := Nat.mul_le_mul_right (StepAP F 1).card (Nat.div_mul_le_self (coeff rs b r + coeff ts b j) 100)
    rw [Nat.mul_comm _ 100,Nat.mul_assoc,Nat.add_mul (coeff rs b r)] at floor
    dsimp only [p]
    unfold marked
    omega
  apply upper lo hi (by omega) legal amount long hp
  intro A sub
  dsimp only [cost]
  have q := charge A sub
  dsimp only [X,Y,p,f,W,P] at q
  omega

def tests (q : ℕ) (rs ts : List Row) (j m r K h ρ : ℕ) (ys zs vs : List ℕ) (b : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (a=b+1)
  | a, n::ns =>
    decide (Costs q rs ts a n m r j K h ρ ys zs vs) && tests q rs ts j m r K h ρ ys zs vs b (n+1) ns

theorem through {q m r a b h ρ : ℕ} (rs ts : List Row) (bs : List ℕ) (j K : ℕ) (ys zs vs ns : List ℕ)
    (height : 500≤h) (low : 9≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) r h ρ 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 5≤K ∧ K<m) (fees : tests q rs ts j m r K h ρ ys zs vs b a ns=true) : Through q m r K a b vs := by
  induction ns generalizing a with
  | nil =>
    have empty : a=b+1 := of_decide_eq_true fees
    intro N v F c T lo hi
    omega
  | cons n ns ih =>
    simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at fees
    intro N v F c T lo hi legal cut mode row smallLayer hitQ
    rcases le_or_gt N n with small|large
    · exact chargeRows rs ts bs height low tall ok checks localTest bounds fees.1 lo small legal cut mode row smallLayer hitQ
    · exact ih fees.2 (by omega) hi legal cut mode row smallLayer hitQ

theorem slices {m r a b h ρ : ℕ} (rs ts : List Row) (bs : List ℕ) (j K : ℕ) (ys zs vs ns : List ℕ)
    (height : 500≤h) (low : 9≤j ∧ j≤r) (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) r h ρ 2 bs=true) (localTest : short rs ts j r h K ys=true)
    (bounds : 5≤K ∧ K<m) (fees : tests m rs ts j m r K h ρ ys zs vs b a ns=true) : Panel m r K a b vs := by
  intro N v F c T lo hi legal cut mode row smallLayer
  apply through rs ts bs j K ys zs vs ns height low tall ok checks localTest bounds fees
    lo hi legal cut (.inl mode) row smallLayer
  exact ⟨T,(actual_sparse_membership.mp cut.omitter).1,by rw [cut.size]; omega,cut.size.le⟩

/-- Test the actual shortest member against the first prefix of more
than N crooked members. A sparse prefix only needs the ordinary fee. -/
theorem exclude {q m a b K : ℕ} {vs : List ℕ}
    (loK : 5≤K) (km : K<m) (qm : q<m) (high : b≤latest.ceiling)
    (all : ∀ v, K≤v → v≤m → v∈vs) (paid : Through q m m K a b vs)
    {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}
    (lo : a≤N) (hi : N≤b) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (hit : ∃ S∈F, 2≤S.card ∧ S.card≤q) : F.card≤B N := by
  rcases FlankPanel.threshold latest law cut (hi.trans high) loK km with
    ⟨v,kv,vm,cr,first,cap⟩|⟨few,_⟩
  · exact paid lo hi law cut (.inl ⟨kv,vm,le_rfl,cr,first,fun _ => cap,by simp⟩)
      (all v kv vm) (by simp) hit
  exact paid lo hi law cut (.inr ⟨qm,rfl,rfl,few⟩) (all m km.le le_rfl) (by simp) hit

end JSP233.GradeBands
