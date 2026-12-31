module

public import Erdos272.Graded.N400.GradeMass
public import Erdos272.Graded.N400.GradeLedger
public import Erdos272.Graded.N400.GradeCell
public import Erdos272.Graded.N400.GradeScreen
public import Erdos272.Graded.N400.GradeInvoice
import all Erdos272.Graded.N400.GradeCharge
import all Erdos272.Graded.N400.GradeWeight

@[expose] public section
namespace JSP233.GradeOmit
open StarCompletion FirstSparseCut20258 GradeWindow PrivatePairExistence SourceBridge208
open APClasses88404 Density41 IntrinsicTriples208 SparseSmall39
open GradeCharge (multiplier fixed)
open PrefixCharge (safe valid rate Five unit)
open GradeCell (short local_bound cells)
open OffsetLine (special budget population)
open JointWindow (chargeAt)
open RowWindow (Row)
open PrimitiveWindow (pay earned)
open GradeMass (mass)
open GradeBlank (owed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000

variable {L N t m h j K ρ D v d u : ℕ} {ys bs : List ℕ} {rs ts : List Row}
  {F A : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

/-- Choose the price of the multi-point marks according to the interval
width. The two lower bands can spend the remaining interval budget. -/
def share (w n l a k : ℕ) :=
  if w=0 ∧ n<500 ∧ (12≤l ∨ n<398 ∧ 11≤l) then 0
  else if n<398 ∧ 3*n/5<w then
    if w≤5*n/8 then 3*multiplier a k/4
    else if k=2 then (if l≤11 then 8*a+100*(a/24) else min 200 (6*a+12))
    else if k=3 then 14*a-60 else multiplier a k
  else multiplier a k

/-- A mark with cutoff 225 uses the two separate interval credits.
Cutoff 226 covers the same cores and pools the doubled progressions. -/
def factor (edge : ℕ) (n l : ℕ) (z : Row) : ℕ :=
  match z with
  | .mark a k w =>
    if k=1 then
      if a=225 then SpanWindow.credit n (l-2) 1 0 w else
        if edge≠0 ∧ 9≤l then GradeBracket.coeff n edge (l-2) w else GradeTwice.charge n (l-2) 1 0 w
    else SpanWindow.credit n (max 1 (l-1-k)) k (share edge n l a k) w
  | _ => GradeCharge.factor n l z

def coeff (edge : ℕ) (rs : List Row) (n l : ℕ) := (rs.map (factor edge n l)).sum

/-- Use the sharper price when the cut bounds every core-avoidance
class. For the other marks use the residual population bound. -/
def revised (edge : ℕ) (n u l : ℕ) (z : Row) : ℕ :=
  match z with
  | .mark a k w =>
    if k=1 then
      if a=225 then priceOne n (l-2) 1 0 w u else
        if edge≠0 ∧ 9≤l then GradeBracket.price n edge (l-2) u w else GradeTwice.budget n (l-2) u w
    else GradeContact.spent n (max 1 (l-1-k)) k a (share edge n l a k) w
  | _ => fixed n l z

def sumPrices (edge : ℕ) (rs : List Row) (N u l : ℕ) := (rs.map (revised edge N u l)).sum
def bill (edge : ℕ) (rs : List Row) (N u l : ℕ) := (sumPrices edge rs N u l+99)/100

/-- A band uses a lower width w, an upper interval count u and a
target residual weight x. Zero indicates an absent endpoint. -/
structure BandPrice where
  w : ℕ
  u : ℕ
  x : ℕ

def floorCount (n w : ℕ) := if w=0 then 0 else GradeBracket.cutoff n w
def weight (t : BandPrice) (n h a : ℕ) :=
  min (h-(n+1)/2) (if t.u=0 then a/100 else max (a/100) (h-t.x))

/-- Settle just the difference between the integral price and the exact
coefficient in hundredths. A surplus is guaranteed at the lower endpoint. -/
def settle (t : BandPrice) (n a p b : ℕ) :=
  b+((100*p-a)*t.u+99)/100-(a-100*p)*floorCount n t.w/100

def quoteAt (t : BandPrice) (rs ts : List Row) (n u m j h ρ : ℕ) : ℕ × ℕ :=
  let a := coeff t.w rs n m+coeff t.w ts n j
  let p := weight t n h a
  (p,settle t n a p (bill t.w rs n u m+bill t.w ts n u j+budget n m*ρ))

def ready (n w l : ℕ) := 4*GradeTwice.count n (l-2)+2≤w

def firstWidth (n m : ℕ) := if n<398 ∧ 11≤m ∧ m≤17 then 5*n/8 else 3*n/5

/-- In the central part of the small window the worst interval
count is close to the upper end. Use a narrower last band there. -/
def lastWidth (n m : ℕ) := if n<388 ∧ m≤15 then 21*n/25 else 4*n/5
def target (n m : ℕ) := if n<388 ∧ m≤15 then 7*n/10 else 2*n/3

def bands (n m j : ℕ) : List BandPrice :=
  let more := n<398 ∧ 11≤m ∧ m≤17
  let w := firstWidth n m
  let v := lastWidth n m
  if (n<500 ∧ (12≤m ∨ more)) ∧ 4*GradeTwice.count n (m-2)+2≤w ∧
      4*GradeTwice.count n (j-2)+2≤w then
    let low : BandPrice := ⟨0,GradeBracket.cutoff n w,0⟩
    if more then [⟨v,0,0⟩,⟨w,GradeBracket.cutoff n v,target n m⟩,low] else [⟨w,0,0⟩,low]
  else [⟨0,0,0⟩]

def quotes (rs ts : List Row) (n u m j h ρ : ℕ) :=
  (bands n m j).map fun t => quoteAt t rs ts n u m j h ρ

/-- A counterexample on a subinterval, viewed as a family on [R]. -/
def Counter (L R : ℕ) (F : Finset (Finset ℤ)) :=
  ∃ x, 2≤L ∧ L≤x ∧ x≤R ∧ Legal (Ground x) F ∧ B x<F.card

/-- One extra point creates i new pairs but only i choose 2 new triples.
Thus h B(x) minus the triple capacity is nondecreasing up to 2h. -/
theorem advance {L x h : ℕ} (le : L≤x) (height : x≤2*h) :
    h*B L+x.choose 3 ≤ h*B x+L.choose 3 := by
  induction x, le using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have step : B i+i≤B (i+1) := by
      unfold B
      rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1=2 from rfl]
      omega
    have cover : i.choose 2≤h*i := by
      rw [Nat.choose_two_right,Nat.mul_comm h]
      have cost := Nat.mul_le_mul_left i (show i-1≤h*2 by omega)
      rw [←Nat.mul_assoc] at cost
      omega
    have gain := Nat.mul_le_mul_left h step
    rw [Nat.mul_add] at gain
    specialize ih (by omega)
    rw [Nat.choose_succ_succ,show Nat.succ 2=3 from rfl]
    omega

/-- Keep the executable comparison in products to avoid recursively
evaluating the binomial coefficients in every row. -/
def fitsAt (L R k h p f : ℕ) : Prop :=
  CenterFill.grid R k h p+6000000*f+1000000*(L*(L-1)*(L-2)) ≤
    6000000*h*(L*(L-1)/2+1+(L-1)/4)+1000000*(R*(R-1)*(R-2))

instance (L R k h p f : ℕ) : Decidable (fitsAt L R k h p f) := by
  unfold fitsAt
  infer_instance

private theorem triple {i : ℕ} (lo : 2 ≤ i) :
    1000000*(i*(i-1)*(i-2))=6000000*i.choose 3 := by
  have h : (1000000:ℝ)*↑(i*(i-1)*(i-2))=6000000*(i.choose 3:ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_sub lo,Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one,
      Nat.cast_ofNat,APResidual208.cast_choose_three]
    ring
  exact_mod_cast h

def fitsAll (L : ℕ) (q : List (ℕ × ℕ)) (n k h z : ℕ) :=
  q.all fun b => decide (fitsAt L n k h b.1 (b.2+z))

def Dense (n w i : ℕ) :=
  GradeBracket.cutoff n w < i ∧ 3*n≤5*(w+1) ∧ w≤n

private theorem chooseBand (n m j i : ℕ) :
    ∃ t∈bands n m j, (t.w≠0 → Dense n t.w i ∧ ready n t.w m ∧ ready n t.w j) ∧
      (t.u≠0 → i≤t.u) := by
  unfold bands
  dsimp only
  split
  · next ok =>
    let w := firstWidth n m
    have cap : ready n w m ∧ ready n w j := ok.2
    by_cases small : i≤GradeBracket.cutoff n w
    · refine ⟨⟨0,GradeBracket.cutoff n w,0⟩,?_,by simp,fun _ => small⟩
      split <;> simp [w]
    have pass : Dense n w i := by
      refine ⟨by omega,?_⟩
      unfold w firstWidth
      split <;> omega
    split
    · by_cases large : GradeBracket.cutoff n (lastWidth n m) < i
      · refine ⟨⟨lastWidth n m,0,0⟩,List.mem_cons_self,fun _ => ⟨⟨large,by dsimp only; unfold lastWidth; split <;> omega⟩,?_⟩,by simp⟩
        have le : w≤lastWidth n m := by unfold w firstWidth lastWidth; split_ifs <;> omega
        exact ⟨le_trans cap.1 le,le_trans cap.2 le⟩
      exact ⟨⟨w,GradeBracket.cutoff n (lastWidth n m),target n m⟩,List.mem_cons_of_mem _ List.mem_cons_self,
        fun _ => ⟨pass,cap⟩,fun _ => le_of_not_gt large⟩
    exact ⟨⟨w,0,0⟩,List.mem_cons_self,fun _ => ⟨pass,cap⟩,by simp⟩
  exact ⟨⟨0,0,0⟩,List.mem_cons_self,by simp,by simp⟩

private theorem settle_le (t : BandPrice) {n i j : ℕ} (h a b : ℕ)
    (inc : j ≤ i) (lo : t.w≠0 → Dense n t.w i) (hi : t.u≠0 → i≤t.u) :
    let p := weight t n h a
    100*(p*j)+100*b≤a*i+100*settle t n a p b := by
  let p := weight t n h a
  have low : floorCount n t.w ≤ i := by
    unfold floorCount
    split
    · exact Nat.zero_le _
    next e => exact (lo e).1.le
  have high : (100*p-a)*i≤(100*p-a)*t.u := by
    by_cases e : t.u=0
    · have le : 100*p≤a := by unfold p weight;rw [ite_eq_left e];omega
      simp [Nat.sub_eq_zero_of_le le]
    exact Nat.mul_le_mul_left _ (hi e)
  have save := Nat.mul_le_mul_left (a-100*p) low
  have paid := Nat.mul_le_mul_left (100*p) inc
  have cmp : (100*p-a)*i=100*(p*i)-a*i := by rw [Nat.sub_mul,Nat.mul_assoc]
  have eq : (a-100*p)*i=a*i-100*(p*i) := by rw [Nat.sub_mul,Nat.mul_assoc]
  rw [Nat.mul_assoc,Nat.mul_assoc] at paid
  change 100*(p*j)+100*b≤a*i+100*settle t n a p b
  unfold settle
  omega

private theorem pick {k z : ℕ} {G : Finset (Finset ℤ)} (sub : G⊆F)
    (paid : fitsAll L (quotes rs ts N u m j h ρ) N k h z=true) :
    ∃ (edge p f : ℕ),
      (edge≠0 → Dense N edge (StepAP F 1).card ∧ ready N edge m ∧ ready N edge j) ∧
      p≤h-(N+1)/2 ∧ fitsAt L N k h p (f+z) ∧
      100*(p*(StepAP G 1).card)+100*(bill edge rs N u m+bill edge ts N u j+budget N m*ρ)≤
        (coeff edge rs N m+coeff edge ts N j)*(StepAP F 1).card+100*f := by
  obtain ⟨t,mem,side,high⟩ := chooseBand N m j (StepAP F 1).card
  have q : quoteAt t rs ts N u m j h ρ∈quotes rs ts N u m j h ρ :=
    List.mem_map_of_mem mem
  have fee := of_decide_eq_true (List.all_eq_true.mp paid _ q)
  have inc : (StepAP G 1).card≤(StepAP F 1).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ sub)
  exact ⟨t.w,_,_,side,min_le_left ..,fee,settle_le t _ _ _ inc (fun e => (side e).1) high⟩

private theorem scaled (edge : ℕ) (start : 290≤N)
    (dense : edge≠0 → Dense N edge (StepAP F 1).card ∧ ready N edge m)
    (law : Legal (Ground N) F) (cut : Cut N F u c T) (lo : 7≤m)
    (sub : A⊆F) (base : ∀ S∈A,2≤S.card) (top : ∀ S∈A,S.card≤225) (ok : rs.all safe=true) :
    100*(∑ S∈A,pay rs m (MaxAPSize S) (Defect S))+
      coeff edge rs N m*(StepAP F 1).card≤sumPrices edge rs N u m+100*(mass F*rate rs) := by
  have caps : Five F (mass F) := fun _ h => Finset.sum_le_sum_of_subset h
  have row (z : Row) (hz : safe z=true) :
      100*(∑ S∈A,earned m (MaxAPSize S) (Defect S) z)+
        factor edge N m z*(StepAP F 1).card≤revised edge N u m z+100*(mass F*unit z) := by
    cases z with
    | pin a k w =>
      exact GradeCharge.one law le_rfl (by decide : 9≤9) sub caps top (.pin a k w) hz
    | mark a k w =>
      by_cases cond : k=1
      swap
      · rw [revised,ite_eq_right cond,factor,ite_eq_right cond]
        have limit : k≤7 ∧ 1≤a := of_decide_eq_true hz
        let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤k ∧ m≤MaxAPSize S+k
        have bound := GradeContact.improved (a:=max 1 (m-1-k)) (b:=a) (k:=k) law
          ((show C⊆A from Finset.filter_subset _ _).trans sub) (by omega)
          (fun S hs => by
            obtain ⟨mem,_,_,hit⟩ := Finset.mem_filter.mp hs
            have := two_le_maxAPSize (base S mem)
            omega)
          (fun S hs => (Finset.mem_filter.mp hs).2.1)
          (fun S hs => (Finset.mem_filter.mp hs).2.2.1) (share edge N m a k) w
        simp only [earned,unit,Nat.mul_zero,Nat.add_zero,←Finset.sum_filter,←Finset.mul_sum]
        exact bound
      rw [revised,ite_eq_left cond,factor,ite_eq_left cond]
      subst k
      let C := A.filter fun S => MaxAPSize S≤a ∧ Defect S≤1 ∧ m≤MaxAPSize S+1
      simp only [earned,unit,Nat.mul_zero,Nat.add_zero,←Finset.sum_filter,←Finset.mul_sum]
      by_cases sep : a=225
      · rw [ite_eq_left sep,ite_eq_left sep]
        exact discount_one (a:=m-2) law cut
          ((show C⊆A from Finset.filter_subset _ _).trans sub) (by omega)
          (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
          (fun S hs => (Finset.mem_filter.mp hs).2.2.1) 0 w
      rw [ite_eq_right sep,ite_eq_right sep]
      by_cases act : edge≠0 ∧ 9≤m
      · rw [ite_eq_left act,ite_eq_left act]
        exact GradeBracket.screen (a:=m-2) law cut
          ((show C⊆A from Finset.filter_subset _ _).trans sub) (by omega)
          (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
          (fun S hs => (Finset.mem_filter.mp hs).2.2.1) start (dense act.1).1.2 (dense act.1).2 (dense act.1).1.1 w
      rw [ite_eq_right act,ite_eq_right act]
      exact GradeTwice.solo (a:=m-2) law cut
        ((show C⊆A from Finset.filter_subset _ _).trans sub) (by omega)
        (fun S hs => by have := (Finset.mem_filter.mp hs).2.2.2; omega)
        (fun S hs => (Finset.mem_filter.mp hs).2.2.1) w
  induction rs with
  | nil => simp [pay,sumPrices,coeff,rate]
  | cons z rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have more := ih ok.2
    have first := row z ok.1
    simp only [pay,sumPrices,coeff,rate,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at more ⊢
    rw [Nat.add_mul,Nat.mul_add (mass F),Nat.mul_add 100]
    omega

/-- The vacant progressions used to pay part of the defect are counted in
G, while the transversal and its defect bound still come from F. -/
private theorem offset {p f x : ℕ} {G : Finset (Finset ℤ)}
    (lx : 2≤L ∧ L≤x ∧ x≤N) (real : Legal (Ground x) F)
    (lo : 290≤N) (hi : N≤698) (_law : Legal (Ground N) F) (sub : G⊆F) (legal : Legal (Ground N) G)
    (long : ∀ S∈G,t≤S.card) (pos : 2≤t) (hp : p+(N+1)/2≤h)
    (paid : fitsAt L N (t-1) h p (f+h*d))
    (fee : h*(CrookedMembers G).card+p*(StepAP G 1).card≤
      (∑ S∈CrookedMembers G,(Pool S).card)+f+∑ d∈Finset.Icc 1 (N-1),GradeBlank.saved G N (t-1) h d) :
    G.card+d≤B x := by
  have extra := Finset.sum_le_sum_of_subset
    (show CrookedMembers G⊆G from Finset.filter_subset _ _) (f:=fun S => (Pool S).card)
  have cost := Nat.mul_le_mul_left 6000000
    (fee.trans (Nat.add_le_add_right (Nat.add_le_add_right extra f) _))
  have actual : Legal (Ground x) G := ⟨fun S hs => real.1 S (sub hs),legal.2⟩
  have cap := GradeBlank.shadow (k:=t-1) (by omega) lx.2.2 actual (by omega) legal hp
    (fun {S} hs _ => by have := long S hs; omega)
  have monotone := Nat.mul_le_mul_left 6000000 (advance (h:=h) lx.2.1 (by omega))
  have eq : L*(L-1)/2+1+(L-1)/4=B L := by rw [B,Nat.choose_two_right]
  unfold fitsAt at paid
  rw [triple lx.1,triple (show 2≤N by omega),eq] at paid
  apply le_of_mul_le_mul_left _ (by omega : 0<6000000*h)
  simp only [Nat.mul_add,←Nat.mul_assoc] at cost cap paid monotone ⊢
  omega

/-- The original cut remains available when the short layer is removed.
Use its avoiders in F and price only the remaining progressions in G. -/
theorem force (lo : 290≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (counter : Counter L N F) (cut : Cut N F u c T)
    (low : 7≤j ∧ j≤m) (height : (N+1)/2≤h)
    (tall : h≤UniformNumeric84364.value 226) (ok : (rs++ts).all safe=true)
    (checks : cells (rs++ts) m h ρ 2 bs=true) (localTest : short rs ts j m h K ys=true)
    (len : 2≤t) (few : (F.filter fun S => S.card<t).card≤d)
    (paid : fitsAll L (quotes rs ts N u m j h ρ) N (t-1) h (D+h*d)=true) :
    let Y := chargeAt ys m K h t
    let X := min Y (chargeAt ys m K h v)
    D<owed F N t h (rate rs+rate ts)+X*(before F m).card+(Y-X)*(before F v).card := by
  dsimp only
  by_contra! lack
  let G := F.filter fun S => ¬S.card<t
  have part : G⊆F := Finset.filter_subset _ _
  have legal : Legal (Ground N) G :=
    ⟨fun S h => law.1 S (part h),fun S h U u => law.2 S (part h) U (part u)⟩
  have long (S) (hs : S∈G) : t≤S.card := le_of_not_gt (Finset.mem_filter.mp hs).2
  have total : (F.filter fun S => S.card<t).card+G.card=F.card := Finset.card_filter_add_card_filter_not _
  obtain ⟨x,lx,le,top,actual,bad⟩ := counter
  apply (show B x<G.card+d by omega).not_ge
  obtain ⟨edge,p,f,cap,bound,validFee,q⟩ := pick (k:=t-1) (z:=D+h*d) part paid
  rw [← Nat.add_assoc] at validFee
  refine offset (f:=f+D) (p:=p) ⟨lx,le,top⟩ actual lo hi law part legal long len (by omega) validFee ?_
  let A := CrookedMembers G
  have sub : A⊆CrookedMembers F := Finset.filter_subset_filter _ part
  let C := A.filter fun S => S.card≤225
  let Y := chargeAt ys m K h t
  let X := min Y (chargeAt ys m K h v)
  have inc : A⊆F := sub.trans (Finset.filter_subset _ _)
  have least (S) (hs : S∈A) := long S (Finset.mem_filter.mp hs).1
  have saved := ok
  simp only [List.all_append,Bool.and_eq_true] at saved
  have top (S) (hs : S∈C) := (Finset.mem_filter.mp hs).2
  have i : C⊆F := (Finset.filter_subset _ _).trans inc
  have base (S) (hs : S∈C) := len.trans (least S (Finset.mem_filter.mp hs).1)
  have x := scaled edge lo (fun e => ⟨(cap e).1,(cap e).2.1⟩) law cut (low.1.trans low.2) i base top saved.1
  have y := scaled edge lo (fun e => ⟨(cap e).1,(cap e).2.2⟩) law cut low.1 i base top saved.2
  have each (S) (hs : S∈A) : h≤(Pool S).card+(if special m S then ρ else 0)+
      (if S.card≤225 then PrimitiveWindow.pay rs m (MaxAPSize S) (Defect S)+
        PrimitiveWindow.pay ts j (MaxAPSize S) (Defect S) else 0)+(if S.card<m then X else 0)+
        (if S.card<v then Y-X else 0) := by
    have out := (Finset.mem_filter.mp (sub hs)).2
    by_cases small : S.card≤225
    · rw [ite_eq_left small]
      have localPay {r} (ge : r≤S.card) := local_bound (by omega : N≤2^18) (law.1 S (inc hs)) ge
        (valid ok) low.2 (by omega) (len.trans (least S hs)) small out checks localTest
      have base := localPay (least S hs)
      change h≤_+(if S.card<m then Y else 0) at base
      unfold X
      by_cases early : S.card<v
      · split_ifs at base ⊢ <;> omega
      have later := localPay (le_of_not_gt early)
      split_ifs at base later ⊢ <;> omega
    exact (UniformCardPool20258.pool_floor (by omega : N≤2^18) (law.1 S (inc hs))
      out (by decide : 4≤226) (by decide) (by omega) tall).trans (by omega)
  let R := A.filter fun S => special m S
  have r : R⊆F := (Finset.filter_subset _ _).trans inc
  have leg : Legal (Ground N) R := ⟨fun S hs => law.1 S (r hs),
    fun S hs U hu => law.2 S (r hs) U (r hu)⟩
  have rare := Nat.mul_le_mul_right ρ (population (l:=m) leg (by omega)
    (fun _ a => (Finset.mem_filter.mp a).2))
  have fewer := Nat.mul_le_mul_left (Y-X) (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<v) sub))
  have size := Nat.mul_le_mul_left X (Finset.card_le_card (Finset.filter_subset_filter
    (fun S => S.card<m) sub))
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm A.card,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
    ←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,
    Finset.sum_add_distrib,Nat.mul_comm _ X,Nat.mul_comm _ (Y-X)] at sum
  rw [Nat.add_mul (coeff edge rs N m)] at q
  dsimp only [C] at x y
  dsimp only [R] at rare
  unfold before at lack
  let refund := ∑ d∈Finset.Icc 1 (N-1), GradeBlank.saved G N (t-1) h d
  change ((rate rs+rate ts)*mass F-refund)+X*_+(Y-X)*_≤D at lack
  rw [Nat.add_mul,Nat.mul_comm (rate rs),Nat.mul_comm (rate ts)] at lack
  dsimp only [refund] at lack
  dsimp only [A,X,Y] at x y sum rare size fewer lack
  unfold bill at q
  omega

theorem emptyLayer (least : ∀ S∈F,t≤S.card) : (F.filter fun S => S.card<t).card≤0 := by
  rw [Finset.filter_eq_empty_iff.mpr (fun S hs => (least S hs).not_gt)]
  exact le_rfl

end JSP233.GradeOmit
