module

public import Erdos272.Graded.N400.GradeLong
public import Erdos272.Counting.N1120.JointShadow
import all Erdos272.Counting.N900.ReachShadow

@[expose] public section
namespace JSP233.GradeOmitted
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open Width1360Window (grid)
open GradeWindow (cutoff)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

/-- The original shadow calculation on the actual ground. The proof of
ReachShadow.total needs only half the ground size for the interval weight. -/
private theorem aggregate {N j t : ℕ} {F : Finset (Finset ℤ)} (lo : 400≤N)
    (hi : N≤698) (law : Legal (Ground N) F) (near : B N≤F.card+t)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → 2<S.card) (hp : (N+1)/2≤j) :
    6000000*j*(N*(N-1)/2+1+(N-1)/4)+6000000*(∑ S∈F,(Pool S).card) ≤
      grid N 2 j 0+6000000*j*((CrookedMembers F).card+t) := by
  have aps := actual_AP_partition (k:=2) (by omega) law steps (steps_in_ground (by omega : 62≤N))
    (fun d _ S hs => long (subset F d hs) (card_two hs))
  rw [←compact_tail_eq (a:=40) (by omega) (steps_in_ground (by omega : 62≤N))] at aps
  have split : (F.filter IsAP).card+(CrookedMembers F).card=F.card := Finset.card_filter_add_card_filter_not _
  have scaled := Nat.mul_le_mul_left (6000000*j) (Nat.add_le_add_right aps (CrookedMembers F).card)
  rw [split] at scaled
  have cap := ReachShadow.total (k:=2) (h:=j) (p:=0) (by omega) law (by omega) long
  rw [B,Nat.choose_two_right] at near
  have fit := Nat.mul_le_mul_left (6000000*j) near
  rw [Nat.mul_add (6000000*j) F.card] at fit
  unfold grid
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one,Nat.mul_zero,Nat.zero_mul] at scaled cap
  rw [Nat.mul_add (6000000*j) 1,Nat.mul_one,Nat.mul_add (6000000*j) (CrookedMembers F).card]
  omega

private def line (a b : ℕ) : Bool :=
  decide (a≤48 ∧ a*116≤3621+b) && (List.range' 33 83).all fun s => decide (a*s≤UniformNumeric84364.value s+b)

private theorem price {N a b : ℕ} {S : Finset ℤ} (hi : N≤698) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (sz : 33≤S.card) (test : line a b=true) :
    a*S.card ≤ (Pool S).card+b := by
  simp only [line,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
  by_cases small : S.card<116
  · have q := test.2 S.card (List.mem_range'_1.mpr ⟨sz,small⟩)
    exact q.trans (Nat.add_le_add_right (UniformCardPool20258.pool_floor (by omega : N≤2^18)
      inside bad (by omega) (by omega) le_rfl le_rfl) _)
  have h := JointAvoiders.pool_margin (by omega : N≤2^11) inside bad (by omega)
  have big : (116:ℝ)≤S.card := by exact_mod_cast le_of_not_gt small
  have slope : (a:ℝ)≤48 := by exact_mod_cast test.1.1
  have start : (a:ℝ)*116≤3621+b := by exact_mod_cast test.1.2
  exact_mod_cast (show (a:ℝ)*S.card≤(Pool S).card+b by
    linarith only [h,big,start,sq_nonneg ((S.card:ℝ)-116),
      mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr big)])

/-- Write s = d + t for the minimum size of a crooked avoider.
The coefficient of t may be negative, so take its positive part. -/
private def excess (n d j r a : ℕ) := 2*j*n-(j+2*j*d+2*r*a)

private def valid (n d j r a b : ℕ) : Prop :=
  (n+1)/2≤j ∧ b+j≤a*d ∧
  8*j*(grid n 2 j 0+6000000*(r*(b+j)+j*n*d))+6000000*(excess n d j r a)^2 <
    24000000*j*(2*j*(n*(n-1)/2+1+(n-1)/4)+j*(d^2+d)+2*r*a*d)

private instance (n d j r a b : ℕ) : Decidable (valid n d j r a b) := by
  unfold valid
  infer_instance

private theorem infeasible {n d j r a b : ℕ} (ok : valid n d j r a b)
    {s y C P : ℝ} (small : (d:ℝ)≤s) (root : C≤s*n-(s^2+s)/2)
    (paid : (r:ℝ)*(a*s-b-j) ≤ P-j*y)
    (budget : 6000000*j*((n*(n-1)/2+1+(n-1)/4:ℕ):ℝ)+6000000*P ≤
      (grid n 2 j 0:ℝ)+6000000*j*(C+y)) : False := by
  have tight : 8*(j:ℝ)*(grid n 2 j 0+6000000*((r:ℝ)*(b+(j:ℝ))+(j:ℝ)*n*d))+
      6000000*(excess n d j r a:ℝ)^2 <
      24000000*j*(2*j*((n*(n-1)/2+1+(n-1)/4:ℕ):ℝ)+j*((d:ℝ)^2+d)+2*r*a*d) := by
    exact_mod_cast ok.2.2
  have diff : 2*(j:ℝ)*n-(j+2*j*d+2*r*a:ℝ) ≤ excess n d j r a := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 2*j*n≤excess n d j r a+(j+2*j*d+2*r*a) by unfold excess; omega)
  have combined : 6000000*j*((n*(n-1)/2+1+(n-1)/4:ℕ):ℝ)+6000000*r*(a*s-b-j) ≤
      (grid n 2 j 0:ℝ)+6000000*j*(s*n-(s^2+s)/2) := by
    linarith only [budget,paid,mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) j)]
  linarith only [tight,mul_le_mul_of_nonneg_left combined (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right diff (sub_nonneg.mpr small))
      (Nat.cast_nonneg (α:=ℝ) j),
    sq_nonneg (2*j*(s-d)-(excess n d j r a:ℝ))]

private def check (l h k x a b : ℕ) : Bool :=
  (List.range' l (h-l)).all fun n => decide (valid n (cutoff n+1) (x*n/100) (k*n) a b)

private theorem region {n l h k x a b : ℕ} (lo : l≤n) (hi : n<h)
    (cost : line a b=true) (ok : check l h k x a b=true) :
    ∃ j a b, line a b=true ∧ valid n (cutoff n+1) j (k*n) a b := by
  refine ⟨x*n/100,a,b,cost,?_⟩
  unfold check at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_range'_1.mpr ⟨lo,by omega⟩))

def factor (n : ℕ) : ℕ :=
  if n<414 then 15 else if n<426 then 12 else if n<460 then 11 else if n<580 then 10 else 9

private theorem estimates {n : ℕ} (lo : 400≤n) (hi : n≤698) :
    ∃ j a b, line a b=true ∧ valid n (cutoff n+1) j (factor n*n) a b := by
  unfold factor
  split
  · exact region (l:=400) (h:=414) (x:=73) (a:=18) (b:=288) (by omega) (by omega)
      (by decide +kernel) (by as_aux_lemma => decide +kernel)
  split
  · exact region (l:=414) (h:=426) (x:=73) (a:=23) (b:=470) (by omega) (by omega)
      (by decide +kernel) (by as_aux_lemma => decide +kernel)
  split
  · exact region (l:=426) (h:=460) (x:=73) (a:=26) (b:=592) (by omega) (by omega)
      (by decide +kernel) (by as_aux_lemma => decide +kernel)
  split
  · by_cases low : n<511
    · exact region (l:=460) (h:=511) (x:=72) (a:=30) (b:=782) (by omega) (by omega)
        (by decide +kernel) (by as_aux_lemma => decide +kernel)
    exact region (l:=511) (h:=580) (x:=68) (a:=32) (b:=886) (by omega) (by omega)
      (by decide +kernel) (by as_aux_lemma => decide +kernel)
  by_cases part : n<610
  · exact region (l:=580) (h:=610) (x:=68) (a:=39) (b:=1312) (by omega) (by omega)
      (by decide +kernel) (by as_aux_lemma => decide +kernel)
  exact region (l:=610) (h:=699) (x:=67) (a:=42) (b:=1516) (by omega) (by omega)
      (by decide +kernel) (by as_aux_lemma => decide +kernel)

/-- Every pair contains the root, and its other point lies in T.
The count lost by dropping all pairs is therefore at most |T|. -/
private theorem estimate {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 400≤N)
    (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F) (near : B N≤F.card)
    (large : ∀ S∈F, S.card≤cutoff N → c∈S)
    {T : Finset ℤ} (ht : T∈(CrookedMembers F).filter (fun S => c∉S))
    {d j r a b : ℕ} (ok : valid N d j r a b) (enough : d≤T.card)
    (each : ∀ S∈(CrookedMembers F).filter (fun S => c∉S), a*T.card≤(Pool S).card+b) :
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
  let D := StarResources30.APSmall (RootPart F c)
  let G := F \ D
  have inc : D⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have subG : G⊆F := Finset.sdiff_subset
  have legal : Legal (Ground N) G := ⟨fun S hs => law.1 S (subG hs),
    fun S hs U hu => law.2 S (subG hs) U (subG hu)⟩
  have keep : E⊆G := fun S hs => Finset.mem_sdiff.mpr ⟨sub hs,fun x =>
    (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp (Finset.mem_filter.mp x).1).2⟩
  have nearG : B N≤G.card+T.card := by
    have all : CommonKernel (Ground N) F c⊆T := fun _ hx =>
      (Finset.mem_filter.mp hx).2 T (Finset.mem_filter.mpr ⟨sub ht,miss⟩)
    have small : D.card≤T.card := (JointResources31.root_small_card_le_kernel c (Ground N) F law).trans
      (Finset.card_le_card all)
    have : G.card+D.card=F.card := Finset.card_sdiff_add_card_eq_card inc
    omega
  have long {S : Finset ℤ} (hs : S∈G) (two : 2≤S.card) : 2<S.card := by
    by_contra! size
    have ap := nonempty_card_le_two_isAP (Finset.card_pos.mp (by omega)) size
    have root := large S (subG hs) (by unfold cutoff; split <;> omega)
    exact (Finset.mem_sdiff.mp hs).2
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨subG hs,root⟩,ap,size⟩)
  have q := Finset.sum_le_sum each
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at q
  have tot := Finset.sum_le_sum_of_subset_of_nonneg keep
    (f:=fun S => (Pool S).card) (fun _ _ _ => by positivity)
  have due : (E.card:ℝ)*(a*T.card:ℝ) ≤ ((∑ S∈G,(Pool S).card:ℕ):ℝ)+(E.card:ℝ)*b := by
    exact_mod_cast q.trans (Nat.add_le_add_right tot _)
  have paid : (b:ℝ)+j≤a*(T.card:ℝ) := by
    exact_mod_cast ok.2.1.trans (Nat.mul_le_mul_left a enough)
  have part : (RootPart H c).card+E.card=H.card := Finset.card_filter_add_card_filter_not _
  have count : (CrookedMembers G).card≤H.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ subG)
  have cap := (aggregate lo hi legal nearG long ok.1).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right count T.card)) _)
  rw [←part,add_right_comm _ E.card T.card] at cap
  have more : ((((RootPart H c).card+T.card:ℕ):ℝ))≤
      (T.card:ℝ)*N-((T.card:ℝ)^2+T.card)/2 := by
    push_cast
    unfold H
    linarith only [root]
  apply infeasible ok (s:=T.card) (C:=(((RootPart H c).card+T.card:ℕ):ℝ)) (y:=E.card)
    (P:=((∑ S∈G,(Pool S).card:ℕ):ℝ)) (by exact_mod_cast enough) more _ (by exact_mod_cast cap)
  have mul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr many : ((r:ℕ):ℝ)≤E.card)
    (show (0:ℝ)≤a*(T.card:ℝ)-b-j by linarith only [paid])
  linarith only [mul,due]

/-- A single supporting line and a completed square bound all possible
minimum sizes, without a separate table of costs for each cardinality. -/
theorem bound {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} (lo : 400≤N)
    (hi : N≤698) (hc : c∈Ground N) (law : Legal (Ground N) F) (near : B N≤F.card)
    (large : ∀ S∈F, S.card≤cutoff N → c∈S) :
    ((CrookedMembers F).filter (fun S => c∉S)).card < factor N*N := by
  obtain ⟨j,a,b,test,ok⟩ := estimates lo hi
  let H := CrookedMembers F
  let E := H.filter fun S => c∉S
  change E.card < factor N*N
  by_contra! many
  have pos : 0<factor N := by unfold factor; split_ifs <;> decide
  have ne : E.Nonempty := Finset.card_pos.mp ((Nat.mul_pos pos (by omega : 0<N)).trans_le many)
  obtain ⟨T,ht,minimal⟩ := Finset.exists_min_image E Finset.card ne
  have sub : E⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have miss := (Finset.mem_filter.mp ht).2
  have enough : cutoff N+1≤T.card := Nat.lt_of_not_ge (fun h => miss (large T (sub ht) h))
  have low : 33≤T.card := by unfold cutoff at enough; split at enough <;> omega
  have each (S) (hs : S∈E) : a*T.card ≤ (Pool S).card+b :=
    (Nat.mul_le_mul_left a (minimal S hs)).trans (price hi (law.1 S (sub hs))
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2 (low.trans (minimal S hs)) test)
  exact not_le_of_gt (estimate lo hi hc law near large ht ok enough each) many

/-- A second supporting line for the smallest grounds. -/
theorem low {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 400≤N) (hi : N≤425) (hc : c∈Ground N) (law : Legal (Ground N) F)
    (near : B N≤F.card) (large : ∀ S∈F, S.card≤cutoff N → c∈S)
    (big : ∀ S∈Avoiders F c, 60≤S.card) :
    ((CrookedMembers F).filter (fun S => c∉S)).card<12*N := by
  let E := (CrookedMembers F).filter fun S => c∉S
  change E.card<12*N
  by_cases pos : E.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp pos,Finset.card_empty]; omega
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image E Finset.card pos
  have enough : 60≤T.card := big T (Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1,(Finset.mem_filter.mp ht).2⟩)
  have tab : (List.range' 400 26).all (fun n => decide
      (valid n 60 (65*n/100) (12*n) 24 510))=true := by decide +kernel
  have ok := of_decide_eq_true (List.all_eq_true.mp tab N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  apply estimate lo (by omega) hc law near large ht ok enough
  intro S hs
  exact (Nat.mul_le_mul_left _ (least S hs)).trans (price (by omega : N≤698)
    (law.1 S (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
    (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2 (by have := least S hs; omega) (by decide +kernel))

end JSP233.GradeOmitted
