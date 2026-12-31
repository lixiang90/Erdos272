module

public import Erdos272.Graded.N339.GradeCentreCert
public import Erdos272.Graded.N290.GradeZoneRows
public import Erdos272.Graded.N290.GradeZoneNet
import all Erdos272.Graded.N339.GradeGapsBands
public import Erdos272.Graded.N400.GradeSaving
import all Erdos272.Graded.N400.GradeSaving

@[expose] public section
namespace JSP233.GradeZone
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open GradeCharge (multiplier fixed)
open PrefixCharge (safe valid rate Five unit)
open GradeOmit (Counter fitsAll coeff fitsAt advance triple)
open GradeSquare (shadowPlus)
open GradeFour (four)
open JointWindow (chargeAt)
open RowWindow (Row)
open PrimitiveWindow (pay earned)
open GradeMass (mass)
open GradeTern (three)
open GradeCentre (Holds quote)
open GradeGaps (Rates bands widths fee sheet local_bound cells short bonus)
open GradeOmit (BandPrice Dense ready)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000

variable {E L N t m h j K : ℕ} {ρ : Rates} {D v u : ℕ} {ys bs : List ℕ} {rs ts : List Row}
  {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

private theorem offset {p f x d : ℕ} {G : Finset (Finset ℤ)}
    (lx : 2≤L ∧ L≤x ∧ x≤N) (real : Legal (Ground x) F)
    (lo : 290≤N) (hi : N≤698) (_law : Legal (Ground N) F) (sub : G⊆F) (legal : Legal (Ground N) G)
    (long : ∀ S∈G,t≤S.card) (pos : 2≤t) (hp : p+(N+1)/2≤h)
    (paid : fitsAt L N (t-1) h p (f+h*d))
    (fee : h*(CrookedMembers G).card+p*(StepAP G 1).card≤
      (∑ S∈CrookedMembers G,(Pool S).card)+f+(h-p)*bank G N (t-1)+∑ d∈Finset.Icc 1 (N-1),GradeBlank.saved G N (t-1) h d) :
    G.card+d≤B x := by
  have extra := Finset.sum_le_sum_of_subset
    (show CrookedMembers G⊆G from Finset.filter_subset _ _) (f:=fun S => (Pool S).card)
  have cost := Nat.mul_le_mul_left 6000000
    (fee.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right extra f) _) _))
  have actual : Legal (Ground x) G := ⟨fun S hs => real.1 S (sub hs),legal.2⟩
  have cap := shadowPlus (k:=t-1) (by omega) lx.2.2 actual (by omega) legal hp (available legal _).1
    (fun {S} hs _ => by have := long S hs; omega)
  have monotone := Nat.mul_le_mul_left 6000000 (advance (h:=h) lx.2.1 (by omega))
  have eq : L*(L-1)/2+1+(L-1)/4=B L := by rw [B,Nat.choose_two_right]
  unfold fitsAt at paid
  rw [triple lx.1,triple (show 2≤N by omega),eq] at paid
  apply le_of_mul_le_mul_left _ (by omega : 0<6000000*h)
  simp only [Nat.mul_add,←Nat.mul_assoc] at cost cap paid monotone ⊢
  omega

/-- Subtract only the part of the price actually earned by the
multi-point rows. The discarded fraction is below one. -/
def net (b : BandPrice) (rs ts : List Row) (n u m j h : ℕ) :=
  (sheet b rs ts n u m j h).1-(extra b.w rs n m+extra b.w ts n j)/100

private theorem refund_le (p a b v : ℕ) :
    100*((h-(p-(a+b)/100))*v)≤100*((h-p)*v)+a*v+b*v := by
  have e : 100*(h-(p-(a+b)/100))≤100*(h-p)+a+b := by omega
  have r := Nat.mul_le_mul_right v e
  rwa [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at r

/-- Charge the nested prefixes below v, V and m using three local bounds. -/
theorem force {V w W : ℕ} {b : BandPrice} (lo : 290≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (counter : Counter L N F) (cut : Cut N F u c T)
    (low : 7≤j ∧ j≤m) (height : (N+1)/2≤h)
    (tall : h≤UniformNumeric84364.value 226) (safeRows : (rs++ts).all safe=true ∧ rate rs=0 ∧ rate ts=0)
    (checks : cells E ((.pin 225 3 w :: .pin 225 4 W :: rs)++ts) m h ρ 2 bs=true) (localTest : short E ρ (.pin 225 3 w :: .pin 225 4 W :: rs) ts j m h K ys=true)
    (len : 2≤t) (leastF : ∀ S∈F,t≤S.card)
    (band : Holds F N m j b)
    (paid : fitsAll L [quote b E rs ts N u m j h ρ] N (t-1) h D=true) :
    let Y := chargeAt ys m K h t
    let X := min Y (chargeAt ys m K h V)
    let Z := max X (min Y (chargeAt ys m K h v))
    D<owedPair F N t h w W (net b rs ts N u m j h)+X*(before F m).card+(Z-X)*(before F V).card+(Y-Z)*(before F v).card := by
  dsimp only
  by_contra! lack
  let G := F.filter fun S => ¬S.card<t
  have part : G⊆F := Finset.filter_subset _ _
  have legal : Legal (Ground N) G :=
    ⟨fun S h => law.1 S (part h),fun S h U u => law.2 S (part h) U (part u)⟩
  have long (S) (hs : S∈G) : t≤S.card := le_of_not_gt (Finset.mem_filter.mp hs).2
  have total : G.card=F.card := by
    rw [show G=F from Finset.filter_true_of_mem (fun S hs => (leastF S hs).not_gt)]
  obtain ⟨x,lx,le,top,actual,bad⟩ := counter
  apply (show B x<G.card+0 by omega).not_ge
  let edge := b.w
  let p := (sheet b rs ts N u m j h).1
  let f := (sheet b rs ts N u m j h).2
  have validFee : GradeOmit.fitsAt L N (t-1) h p (f+fee N E ρ+D) :=
    of_decide_eq_true (List.all_eq_true.mp paid _ List.mem_cons_self)
  have bound : p≤h-(N+1)/2 := min_le_left ..
  have cap := band.1
  have sz : (StepAP G 1).card≤(StepAP F 1).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ part)
  have q : 100*(p*(StepAP G 1).card)+100*(GradeOmit.bill edge rs N u m+GradeOmit.bill edge ts N u j)≤
      (coeff edge rs N m+coeff edge ts N j)*(StepAP F 1).card+100*f :=
    GradeGaps.settle_le b h (coeff edge rs N m+coeff edge ts N j) (GradeOmit.bill edge rs N u m+GradeOmit.bill edge ts N u j) sz (fun e => (cap e).1) band.2
  refine offset (h:=h) (d:=0) (f:=f+fee N E ρ+D) (p:=p) ⟨lx,le,top⟩ actual lo hi law part legal
    long len (by omega) (by rw [Nat.mul_zero,Nat.add_zero];exact validFee) ?_
  let A := CrookedMembers G
  have sub : A⊆CrookedMembers F := Finset.filter_subset_filter _ part
  let C := A.filter fun S => S.card≤225
  let Y := chargeAt ys m K h t
  let X := min Y (chargeAt ys m K h V)
  let Z := max X (min Y (chargeAt ys m K h v))
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have least (S) (hs : S∈A) := long S (Finset.mem_filter.mp hs).1
  obtain ⟨ok,rz,tz⟩ := safeRows
  have saved := ok
  simp only [List.all_append,Bool.and_eq_true] at saved
  have top (S) (hs : S∈C) := (Finset.mem_filter.mp hs).2
  have i : C⊆F := (Finset.filter_subset _ _).trans inc
  have base (S) (hs : S∈C) := len.trans (least S (Finset.mem_filter.mp hs).1)
  have x := scaled edge lo (fun e => ⟨(cap e).1,(cap e).2.1⟩) law (available law (t-1)).2 cut (low.1.trans low.2) i base top saved.1
  have y := scaled edge lo (fun e => ⟨(cap e).1,(cap e).2.2⟩) law (available law (t-1)).2 cut low.1 i base top saved.2
  have valid3 : ((Row.pin 225 3 w :: .pin 225 4 W :: rs)++ts).all Row.valid=true := by
    rw [List.cons_append,List.cons_append,List.all_cons,List.all_cons,valid ok]; rfl
  have each (S) (hs : S∈A) : h≤(Pool S).card+bonus E ρ S+
      (if S.card≤225 then PrimitiveWindow.pay (.pin 225 3 w :: .pin 225 4 W :: rs) m (MaxAPSize S) (Defect S)+
        PrimitiveWindow.pay ts j (MaxAPSize S) (Defect S) else 0)+(if S.card<m then X else 0)+
        (if S.card<V then Z-X else 0)+(if S.card<v then Y-Z else 0) := by
    have out := (Finset.mem_filter.mp (sub hs)).2
    by_cases small : S.card≤225
    · rw [ite_eq_left small]
      have localPay {r} (ge : r≤S.card) := local_bound (by omega : N≤2^18) (law.1 S (inc hs)) ge
        valid3 low.2 (by omega) (len.trans (least S hs)) small out checks localTest
      have base := localPay (least S hs)
      change h≤_+(if S.card<m then Y else 0) at base
      have xz : X≤Z := le_max_left ..
      have xy : X≤Y := min_le_left ..
      have zy : Z≤Y := max_le xy (min_le_left ..)
      by_cases early : S.card<v
      · rw [ite_eq_left early]
        by_cases mid : S.card<V
        · rw [ite_eq_left mid]; split_ifs at base ⊢ <;> omega
        have last := localPay (le_of_not_gt mid)
        rw [ite_eq_right mid]
        unfold X
        split_ifs at base last ⊢ <;> omega
      have later := localPay (le_of_not_gt early)
      by_cases mid : S.card<V
      · rw [ite_eq_left mid,ite_eq_right early]
        unfold Z X
        split_ifs at base later ⊢ <;> omega
      have last := localPay (le_of_not_gt mid)
      rw [ite_eq_right mid,ite_eq_right early]
      unfold X
      split_ifs at base last ⊢ <;> omega
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S (inc hs))
      out (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
  have rare := GradeGaps.total (A:=A) (N:=N) ⟨fun S hs => law.1 S (inc hs),
    fun S hs U hu => law.2 S (inc hs) U (inc hu)⟩ E ρ
  have other := Nat.mul_le_mul_left (Z-X) (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<V) sub))
  have fewer := Nat.mul_le_mul_left (Y-Z) (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<v) sub))
  have size := Nat.mul_le_mul_left X (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<m) sub))
  have pin : (∑ S∈C,PrimitiveWindow.pay (.pin 225 3 w :: .pin 225 4 W :: rs) m (MaxAPSize S) (Defect S)) ≤
      w*three F+W*four F + ∑ S∈C,PrimitiveWindow.pay rs m (MaxAPSize S) (Defect S) := by
    have p : (∑ S∈C,min 3 (Defect S))≤three F :=
      Finset.sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => Nat.zero_le _)
    have q : (∑ S∈C,min 4 (Defect S))≤four F :=
      Finset.sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => Nat.zero_le _)
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_left w p) (Nat.mul_le_mul_left W q)) _)
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hs
    simp [PrimitiveWindow.pay,PrimitiveWindow.earned,(maxAPSize_le_card S).trans (top S hs),Nat.add_assoc]
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,
    Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Nat.mul_comm _ X,Nat.mul_comm _ (Z-X),Nat.mul_comm _ (Y-Z)] at sum
  rw [Nat.add_mul (coeff edge rs N m)] at q
  dsimp only [C] at x y pin
  unfold before at lack
  let refund := ∑ d∈Finset.Icc 1 (N-1), GradeBlank.saved G N (t-1) h d
  let a := extra edge rs N m
  let g := extra edge ts N j
  have saving := refund_le (h:=h) p (extra edge rs N m) (extra edge ts N j) (bank F N (t-1))
  change (w*three F+W*four F-((h-(p-(a+g)/100))*bank F N (t-1)+refund))+X*_+(Z-X)*_+(Y-Z)*_≤D at lack
  simp only [rz,tz,Nat.mul_zero] at x y
  dsimp only [refund] at lack
  dsimp only [A,Z,X,Y] at x y pin sum rare size other fewer lack
  rw [show bank G N (t-1)=bank F N (t-1) by rw [show G=F from Finset.filter_true_of_mem (fun S hs => (leastF S hs).not_gt)]]
  dsimp only [a,g] at lack
  unfold GradeOmit.bill at q
  omega

end JSP233.GradeZone
