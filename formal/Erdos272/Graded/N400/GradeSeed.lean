module

public import Erdos272.Graded.N400.GradeTransversal
public import Erdos272.Graded.N400.GradeRare
import all Erdos272.Graded.N400.GradeTransversal

@[expose] public section
namespace JSP233.GradeSeed
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open CenterFill (grid)
open GradeWindow (cutoff)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- Count the short progressions against the shortest crooked avoider.
Here s is its observed size, so the quadratic price now uses n+9. -/
private theorem aggregate {N j t : ℕ} {F : Finset (Finset ℤ)} (lo : 400≤N)
    (hi : N≤698) (law : Legal (Ground N) F) (near : B N≤F.card+t)
    (long : ∀ d, ∀ S∈StepAP F d, 4<S.card) (hp : (N+1)/2≤j) :
    6000000*j*(N*(N-1)/2+1+(N-1)/4)+6000000*(∑ S∈F,(Pool S).card) ≤
      grid N 4 j 0+6000000*j*((CrookedMembers F).card+t) := by
  have aps := actual_AP_partition (k:=4) (by omega) law steps (steps_in_ground (by omega : 62≤N))
    (fun d _ S hs => long d S hs)
  rw [←compact_tail_eq (a:=40) (by omega) (steps_in_ground (by omega : 62≤N))] at aps
  have split : (F.filter IsAP).card+(CrookedMembers F).card=F.card := Finset.card_filter_add_card_filter_not _
  have scaled := Nat.mul_le_mul_left (6000000*j) (Nat.add_le_add_right aps (CrookedMembers F).card)
  rw [split] at scaled
  have cap := GradeWindow.shadow lo law hp long
  rw [B,Nat.choose_two_right] at near
  have fit := Nat.mul_le_mul_left (6000000*j) near
  rw [Nat.mul_add (6000000*j) F.card] at fit
  unfold grid
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one,Nat.mul_zero,Nat.zero_mul] at scaled cap
  rw [Nat.mul_add (6000000*j) 1,Nat.mul_one,Nat.mul_add (6000000*j) (CrookedMembers F).card]
  omega

/-- With y avoiders and at most q below the high price, the two
quadratic lower bounds have total leading coefficient y/2 - 41q/200. -/
private theorem mass {n : ℕ} {E : Finset (Finset ℤ)} (hi : n≤698)
    (law : Legal (Ground n) E) (bad : ∀ S∈E,¬IsAP S) {l s : ℕ}
    (lo : 36≤l) (le : l≤s) (least : ∀ S∈E,s≤S.card) :
    100*(E.card:ℝ)*((s:ℝ)-4)^2 ≤
      200*((∑ S∈E,(Pool S).card:ℕ):ℝ)+
        GradeRare.limit n l*(41*(s:ℝ)^2-200*s+1600) := by
  let D := E.filter fun S => 2*(Pool S).card<(s-4)^2
  have sub : D⊆E := Finset.filter_subset _ _
  have d := GradeRare.population
    (n:=n) (A:=D) ⟨fun S h => law.1 S (sub h),fun S h T k => law.2 S (sub h) T (sub k)⟩
    hi (lo.trans le) (fun S h => bad S (sub h)) (fun S h => least S (sub h))
    (fun S h => (Finset.mem_filter.mp h).2)
  have mono := GradeRare.pay (n:=n) le lo
  have base (S) (h : S∈E) : 59*(s:ℝ)^2-600*s≤200*(Pool S).card := by
    have len := least S h
    by_cases sm : s<93
    · have ok : (List.range' 36 57).all (fun i => decide
          (59*i^2≤600*i+200*UniformNumeric84364.value i))=true := by decide +kernel
      have price := of_decide_eq_true (List.all_eq_true.mp ok s (List.mem_range'_1.mpr (by omega)))
      have p := UniformCardPool20258.pool_floor (by omega : n≤2^18)
        (law.1 S h) (bad S h) (by omega) (by omega) len le_rfl
      rw [sub_le_iff_le_add']
      exact_mod_cast price.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _)
    have u := JointAvoiders.pool_margin (by omega : n≤2^11) (law.1 S h) (bad S h) (by omega)
    have big : (93:ℝ)≤s := by exact_mod_cast (show 93≤s by omega)
    have order : (s:ℝ)≤S.card := by exact_mod_cast len
    linarith only [u,mul_nonneg (sub_nonneg.mpr order)
      (show 0≤59*((S.card:ℝ)+s)-600 by linarith only [big,order])]
  let K : ℝ := 41*(s:ℝ)^2-200*s+1600
  have each (S) (h : S∈E) : 100*((s:ℝ)-4)^2≤200*((Pool S).card:ℝ)+
      (if 2*(Pool S).card<(s-4)^2 then K else 0) := by
    split
    · unfold K; linarith only [base S h]
    rename_i k
    have a : (((s-4:ℕ):ℝ))^2≤2*(Pool S).card := by exact_mod_cast le_of_not_gt k
    rw [Nat.cast_sub (by omega : 4≤s),Nat.cast_ofNat] at a
    linarith only [a]
  have all := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,←Finset.mul_sum,←Nat.cast_sum] at all
  have kp : 0≤K := by unfold K; linarith only [sq_nonneg ((s:ℝ)-3),show (36:ℝ)≤s by exact_mod_cast (lo.trans le)]
  have p := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (d.trans mono) : (D.card:ℝ)≤GradeRare.limit n l) kp
  unfold D at p
  unfold K at all p
  linarith only [all,p]

def curve (j r q : ℕ) := 100*(j+r)-41*q
def slope (n j r q : ℕ) := 100*j*(2*n+17)+800*r-200*q
def valid (n l j r : ℕ) : Prop :=
  let q := GradeRare.limit n l
  let a := curve j r q
  let b := slope n j r q
  (n+1)/2≤j ∧ q≤r ∧ 2*j≤(l-4)^2 ∧
    4*a*(grid n 4 j 0+30000*(b*l+200*j*r+1600*q))+30000*(b-2*a*l)^2 <
      120000*a*(200*j*(n*(n-1)/2+1+(n-1)/4)+1600*r+a*l^2)

instance (n l j r : ℕ) : Decidable (valid n l j r) := by
  unfold valid
  infer_instance

/-- Minimize the quadratic on the ray starting at the known lower
bound for the shortest crooked avoider. -/
private theorem ray {a b u v l z s : ℝ} (ha : 0≤a) (le : l≤s) (diff : b-2*a*l≤z)
    (test : 4*a*(u+30000*b*l)+30000*z^2 < 4*a*(v+30000*a*l^2))
    (cap : v+30000*a*s^2≤u+30000*b*s) : False := by
  linarith only [test,mul_le_mul_of_nonneg_left cap ha,
    mul_nonneg ha (mul_nonneg (sub_nonneg.mpr diff) (sub_nonneg.mpr le)),
    sq_nonneg (2*a*(s-l)-z)]

private theorem infeasible {n l j r : ℕ} (ok : valid n l j r)
    (lo : 36≤l) {s C y P : ℝ} (small : (l:ℝ)≤s) (many : (r:ℝ)≤y)
    (root : C≤s*(n+9)-(s^2+s)/2)
    (paid : 100*y*(s-4)^2≤200*P+GradeRare.limit n l*(41*s^2-200*s+1600))
    (budget : 6000000*j*((n*(n-1)/2+1+(n-1)/4:ℕ):ℝ)+6000000*P ≤
      (grid n 4 j 0:ℝ)+6000000*j*(C+y)) : False := by
  let q := GradeRare.limit n l
  let a := curve j r q
  let b := slope n j r q
  let goal := n*(n-1)/2+1+(n-1)/4
  let z := b-2*a*l
  obtain ⟨_,qr,room,test⟩ := ok
  have price : (2:ℝ)*j≤(s-4)^2 := by
    have p : (2:ℝ)*j≤((l-4:ℕ):ℝ)^2 := by exact_mod_cast room
    rw [Nat.cast_sub (by omega : 4≤l),Nat.cast_ofNat] at p
    exact p.trans (pow_le_pow_left₀ (by linarith only [show (36:ℝ)≤l by exact_mod_cast lo])
      (sub_le_sub small le_rfl) _)
  have d : (b:ℝ)-2*a*l≤z := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show b≤z+2*a*l by unfold z; omega)
  have tight : 4*(a:ℝ)*((grid n 4 j 0:ℝ)+30000*((b:ℝ)*l+200*j*r+1600*q))+
      30000*(z:ℝ)^2<120000*(a:ℝ)*(200*(j:ℝ)*goal+1600*r+a*(l:ℝ)^2) := by
    exact_mod_cast test
  apply ray (u:=(grid n 4 j 0:ℝ)+30000*(200*(j:ℝ)*r+1600*q))
    (v:=30000*(200*(j:ℝ)*goal+1600*r)) (Nat.cast_nonneg a) small d
    (by linarith only [tight])
  have ae : (a:ℝ)=100*((j:ℝ)+r)-41*q := by
    change q≤r at qr
    unfold a curve
    rw [Nat.cast_sub (by omega : 41*q≤100*(j+r))]
    push_cast; rfl
  have be : (b:ℝ)=100*(j:ℝ)*(2*n+17)+800*r-200*q := by
    change q≤r at qr
    unfold b slope
    rw [Nat.cast_sub (by omega : 200*q≤100*j*(2*n+17)+800*r)]
    push_cast; rfl
  rw [ae,be]
  unfold goal q
  linarith only [budget,paid,mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) j),
    mul_nonneg (sub_nonneg.mpr many) (sub_nonneg.mpr price)]

theorem estimate {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 400≤N)
    (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F) (near : B N≤F.card)
    (large : ∀ S∈F, S.card≤cutoff N → c∈S)
    {T : Finset ℤ} (ht : T∈(CrookedMembers F).filter (fun S => c∉S))
    {l j r : ℕ} (ok : valid N l j r) (base : 36≤l) (enough : l≤T.card)
    (least : ∀ S∈(CrookedMembers F).filter (fun S => c∉S), T.card≤S.card) :
    ((CrookedMembers F).filter (fun S => c∉S)).card<r := by
  let H := CrookedMembers F
  let E := H.filter fun S => c∉S
  change E.card<r
  by_contra! many
  have sub : E⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have miss := (Finset.mem_filter.mp ht).2
  have proper : T ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨law.1 T (sub ht),fun he => miss (he ▸ hc)⟩
  have sz : T.card < N := by simpa only [ground_card] using Finset.card_lt_card proper
  have root := MixedOmitter20258.actual_quadratic (by omega : 2≤N) law (sub ht) miss sz
  unfold ShortTransversal20258.rootPrice at root
  let D := (F.filter IsAP).filter fun S => S.card≤4
  let G := F \ D
  have inc : D⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have subG : G⊆F := Finset.sdiff_subset
  have legal : Legal (Ground N) G := ⟨fun S hs => law.1 S (subG hs),
    fun S hs U hu => law.2 S (subG hs) U (subG hu)⟩
  have keep : E⊆G := fun S hs => Finset.mem_sdiff.mpr ⟨sub hs,fun x =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp x).1).2⟩
  have nearG : B N≤G.card+T.card*10 := by
    have card : D.card≤T.card*10 := by
      apply le_trans (GradeWindow.short_lines (d:=4) miss _) (Nat.mul_le_mul le_rfl (by decide))
      intro S hs
      obtain ⟨ap,len⟩ := Finset.mem_filter.mp hs
      have key := large S (inc hs) (by unfold cutoff; split <;> omega)
      exact ⟨(Finset.mem_filter.mp ap).2,key,len,isAP_nonempty (law.2 S (inc hs) T (sub ht)
        (by rintro rfl; exact miss key))⟩
    have : G.card+D.card=F.card := Finset.card_sdiff_add_card_eq_card inc
    omega
  have long (d) (S) (hs : S∈StepAP G d) : 4<S.card := by
    have inG := subset G d hs
    exact lt_of_not_ge fun sz => (Finset.mem_sdiff.mp inG).2
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨subG inG,is_ap hs⟩,sz⟩)
  have tot := Finset.sum_le_sum_of_subset_of_nonneg keep
    (f:=fun S => (Pool S).card) (fun _ _ _ => by positivity)
  have part : (RootPart H c).card+E.card=H.card := Finset.card_filter_add_card_filter_not _
  have count : (CrookedMembers G).card≤H.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ subG)
  have cap := (aggregate lo hi legal nearG long ok.1).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right count (T.card*10))) _)
  rw [←part,add_right_comm _ E.card (T.card*10)] at cap
  have more : ((((RootPart H c).card+T.card*10:ℕ):ℝ))≤
      (T.card:ℝ)*(N+9)-((T.card:ℝ)^2+T.card)/2 := by
    push_cast
    unfold H
    linarith only [root]
  have paid := mass (E:=E) hi
    ⟨fun S h => law.1 S (sub h),fun S h U u => law.2 S (sub h) U (sub u)⟩
    (fun S h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2) base enough least
  apply infeasible ok base (s:=T.card) (C:=(((RootPart H c).card+T.card*10:ℕ):ℝ)) (y:=E.card)
    (P:=((∑ S∈G,(Pool S).card:ℕ):ℝ)) (by exact_mod_cast enough) (by exact_mod_cast many)
    more _ (by exact_mod_cast cap)
  exact paid.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr tot) (by norm_num)) le_rfl)

theorem count {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 400≤N) (hi : N≤698)
    (hc : c∈Ground N) (law : Legal (Ground N) F) (near : B N≤F.card)
    (large : ∀ S∈F, S.card≤cutoff N → c∈S)
    {l j r : ℕ} (ok : valid N l j r) (base : 36≤l) (pos : 0<r)
    (enough : ∀ S∈F,c∉S → l≤S.card) :
    ((CrookedMembers F).filter (fun S => c∉S)).card<r := by
  let E := (CrookedMembers F).filter fun S => c∉S
  change E.card<r
  rcases E.eq_empty_or_nonempty with h|h
  · rwa [h,Finset.card_empty]
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image E Finset.card h
  exact estimate lo hi hc law near large ht ok base
    (enough T (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2) least

end JSP233.GradeSeed
