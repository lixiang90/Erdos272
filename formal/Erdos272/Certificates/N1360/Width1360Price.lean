module

public import Erdos272.Certificates.N1420.FusionBands

@[expose] public section
namespace JSP233.Width1360Window
open StarCompletion PrivatePairExistence APGeometry APShadowCapacity16858 IntrinsicTriples208
open APClasses88404 APClassFrame88404 ResidueCapacity20258 ResidueJoint20258
open ProgressionLengths20258 ProgressionPartition20258 StrideQuotients20258
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000

/-- Lower bounds for the sieve factors, in millionths. -/
def lower : ℕ → ℕ
  | 2 => 950775 | 3 => 987343 | 5 => 995305 | 7 => 998216
  | 11 => 998966 | 13 => 999421 | 17 => 999625 | 19 => 999770
  | 23 => 999852 | 29 => 999893 | 31 => 999927 | 37 => 999947
  | 41 => 999961 | 43 => 999974 | 47 => 999984 | 53 => 999990
  | 59 => 999995 | 61 => 1000000 | _ => 0

private theorem lower_valid {d : ℕ} (hd : d∈steps) :
    lower d≤1500000 ∧ (lower d:ℝ)≤1000000*(beta d:ℝ) := by
  have h := (by decide +kernel : ∀ i∈PairError20258.steps,
    lower i≤1500000 ∧ (lower i:ℚ)≤1000000*beta i) d (List.mem_toFinset.mp hd)
  exact ⟨h.1,by exact_mod_cast h.2⟩

/-- Charge only the width w against the shadow. A member of size >k
can receive the remaining h-w only in one of the admissible slots. -/
def bill (n k h p d : ℕ) : ℕ :=
  if d=1 then 6000000*n*(h-p)+722436*(h-p)^3+1000000*n else
  let w := n/d
  6000000*w^2+(1500000-lower d)*w^3+1000000*w+6000000*(h-w)*tail w k

private theorem endpoint {a y w : ℝ} (ha : a≤1) (hy : 0≤y) (hw : 2*y≤w) :
    6*w*y^2-8*a*y^3 ≤ (3/2-a)*w^3 := by
  have t := pow_le_pow_left₀ (by positivity : 0≤2*y) hw 3
  linarith only [mul_nonneg (sq_nonneg (w-2*y)) (show 0≤w+4*y by linarith),
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr t)]

private theorem nonunit {b d k h p : ℕ} {F : Finset (Finset ℤ)}
    (hb : 1≤b) (hd : d∈steps) (ne : d≠1) (legal : Legal (Ground b) F)
    (long : ∀ S∈StepAP F d, k<S.card) :
    6000000*((h:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card) ≤
      (bill (b-1) k h p d:ℝ) := by
  obtain ⟨f⟩ := frame_nonempty hb (positive hd) legal
  obtain ⟨y,hy,hyf,count,shadow⟩ := geometry f (positive hd)
  let w := (b-1)/d
  have size : (f.size:ℝ)-1 ≤ w := by
    have hr : (d:ℝ)*((f.size-1:ℕ):ℝ)≤((b-1:ℕ):ℝ) := by
      simpa only [Nat.cast_sub f.size_positive,Nat.cast_sub hb,Nat.cast_one] using f.span
    have hs : d*(f.size-1)≤b-1 := by exact_mod_cast hr
    have hf : f.size-1≤w := (Nat.le_div_iff_mul_le (positive hd)).mpr (by rwa [Nat.mul_comm])
    have hc : ((f.size-1:ℕ):ℝ)≤w := by exact_mod_cast hf
    simpa only [Nat.cast_sub f.size_positive,Nat.cast_one] using hc
  have ha : 0≤(beta d:ℝ) := by exact_mod_cast (beta_range hd).1.le
  have hu : (beta d:ℝ)≤1 := by exact_mod_cast (beta_range hd).2
  have hw := Nat.cast_nonneg (α:=ℝ) w
  have lim := endpoint hu hy (hyf.trans size)
  obtain ⟨safe,factor⟩ := lower_valid hd
  have base : 6000000*((w:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card) ≤
      6000000*(w:ℝ)^2+(1500000-(lower d:ℝ))*w^3+1000000*w := by
    linarith only [mul_le_mul_of_nonneg_left (count.trans (add_le_add_right size _)) hw,
      mul_le_mul_of_nonneg_left (shadow.trans (add_le_add_right size _)) ha,
      mul_le_mul_of_nonneg_right hu hw,lim,mul_le_mul_of_nonneg_right factor (pow_nonneg hw 3)]
  have slots := ProgressionTail20258.actual_step_tail hb (positive hd) legal long
  have extra : ((h-w:ℕ):ℝ)*(StepAP F d).card ≤ ((h-w:ℕ):ℝ)*tail w k := by
    exact_mod_cast Nat.mul_le_mul_left (h-w) slots
  have height : (h:ℝ)≤w+((h-w:ℕ):ℝ) := by exact_mod_cast (show h≤w+(h-w) by omega)
  rw [bill,ite_eq_right ne]
  change _ ≤ ((6000000*w^2+(1500000-lower d)*w^3+1000000*w+6000000*(h-w)*tail w k:ℕ):ℝ)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub safe,Nat.cast_ofNat]
  linarith only [base,extra,mul_le_mul_of_nonneg_right height (Nat.cast_nonneg (α:=ℝ) (StepAP F d).card)]

private theorem unit {b k h p : ℕ} {F : Finset (Finset ℤ)}
    (hb : 1≤b) (hd : 1∈steps) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h) :
    6000000*((h:ℝ)*(StepAP F 1).card-(beta 1:ℝ)*(APShadow (StepAP F 1)).card) ≤
      (bill (b-1) k h p 1:ℝ)+6000000*p*(StepAP F 1).card := by
  let x : ℝ := ((h-p:ℕ):ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<h-p by omega)
  have span : (b:ℝ)-1≤2*x := by
    have ht : (b:ℝ)≤2*x := by unfold x; exact_mod_cast (show b≤2*(h-p) by omega)
    linarith
  have bound := class_response hb hd hx span legal
  simp only [response,Nat.div_one,ite_true] at bound
  have coeff : 1/(12*(beta 1:ℝ)^2)≤120406/1000000 := by
    have c := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : 1/(12*(beta 1)^2)≤(120406/1000000:ℚ))
    push_cast at c
    exact c
  have hu : (beta 1:ℝ)≤1 := by exact_mod_cast (beta_range hd).2
  have paid := mul_le_mul_of_nonneg_right bound hx.le
  rw [sub_mul,div_mul_cancel₀ _ hx.ne',add_mul,add_mul,show (beta 1:ℝ)*((b-1:ℕ):ℝ)/(6*x)*x=
    (beta 1:ℝ)*((b-1:ℕ):ℝ)/6 by field_simp,
    show x^2/(12*(beta 1:ℝ)^2)*x=1/(12*(beta 1:ℝ)^2)*x^3 by ring] at paid
  have eq : (h:ℝ)=x+p := by unfold x; exact_mod_cast (show h=h-p+p by omega)
  simp only [bill,ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq]
  linarith only [paid,mul_le_mul_of_nonneg_right coeff (pow_nonneg hx.le 3),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (b-1))]

def base (b k h p : ℕ) : ℕ :=
  let n := b-1
  (∑ d∈steps, bill n k h p d)+1000000*b*n*(b-2)+6000*(99*n^2+210*n+120)

private theorem total {b k h p : ℕ} {F : Finset (Finset ℤ)}
    (hb : 62≤b) (legal : Legal (Ground b) F) (hp : p+(b+1)/2≤h)
    (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card) :
    6000000*(h*(∑ d∈steps,(StepAP F d).card)+(∑ S∈F,(Pool S).card)) ≤
      base b k h p+6000000*p*(StepAP F 1).card := by
  have hb1 : 1≤b := by omega
  have hb2 : 2≤b := by omega
  have one : 1∈steps := List.mem_toFinset.mpr (by decide)
  have each (d : ℕ) (hd : d∈steps) :
      6000000*((h:ℝ)*(StepAP F d).card-(beta d:ℝ)*(APShadow (StepAP F d)).card) ≤
      (bill (b-1) k h p d:ℝ)+(if d=1 then 6000000*(p:ℝ)*(StepAP F 1).card else 0) := by
    by_cases e : d=1
    · subst d
      rw [ite_eq_left rfl]
      exact unit hb1 one legal hp
    rw [ite_eq_right e,add_zero]
    exact nonunit hb1 hd e legal (fun S hs => long (subset F d hs) (card_two hs))
  have aggregate := Finset.sum_le_sum each
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left one] at aggregate
  have cap := (Rat.cast_le (K:=ℝ)).mpr (actual_capacity hb1 legal)
  push_cast at cap
  rw [APResidual208.cast_choose_three] at cap
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold base
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sum,Nat.cast_sub hb1,
    Nat.cast_sub hb2,Nat.cast_one,Nat.cast_ofNat]
  linarith only [aggregate,cap]

def grid (b k h p : ℕ) :=
  base b k h p+6000000*h*(1+compactTail (b-1) k 40 steps)

def fits (a b k h p fee : ℕ) : Prop :=
  grid b k h p+6000000*fee ≤ 6000000*h*(a*(a-1)/2+1+(a-1)/4)

instance (a b k h p fee : ℕ) : Decidable (fits a b k h p fee) := by
  unfold fits
  infer_instance

/-- The same family on the larger ground still has its original minimum
length. The endpoint target uses monotonicity in the other direction. -/
theorem upper {a b N k h p fee : ℕ} {F : Finset (Finset ℤ)}
    (lo : a≤N) (hi : N≤b) (low : 62≤a) (legal : Legal (Ground N) F)
    (valid : fits a b k h p fee) (long : ∀ {S : Finset ℤ}, S∈F → 2≤S.card → k<S.card)
    (hp : p+(b+1)/2≤h)
    (source : ∀ A : Finset (Finset ℤ), A⊆CrookedMembers F →
      h*A.card+p*(StepAP F 1).card≤(∑ S∈A,(Pool S).card)+fee) : F.card≤B N := by
  let H := CrookedMembers F
  have hsub : H⊆F := Finset.filter_subset _ _
  have padded : Legal (Ground b) F := by
    refine ⟨fun S hs y hy => ?_,legal.2⟩
    obtain ⟨l,u⟩ := (mem_ground N y).mp (legal.1 S hs hy)
    exact (mem_ground b y).mpr ⟨l,u.trans (by exact_mod_cast hi)⟩
  have mass := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=fun S => (Pool S).card)
    (fun _ _ _ => Nat.zero_le _)
  have expense := Nat.mul_le_mul_left 6000000 ((source H (Finset.Subset.refl _)).trans
      (Nat.add_le_add_right mass fee))
  have width := steps_in_ground (by omega : 62≤b)
  have aps := actual_AP_partition (k:=k) (by omega) padded steps width
    (fun d _ S hs => long (subset F d hs) (card_two hs))
  rw [←compact_tail_eq (a:=40) (by omega) width] at aps
  have split : (F.filter IsAP).card+H.card=F.card := Finset.card_filter_add_card_filter_not _
  have scaled := Nat.mul_le_mul_left (6000000*h) ((Nat.add_le_add_right aps H.card))
  rw [split] at scaled
  have cap := total (by omega) padded hp long
  have target : a*(a-1)/2+1+(a-1)/4≤B N := by
    rw [B,Nat.choose_two_right]
    have := Nat.mul_le_mul lo (Nat.sub_le_sub_right lo 1)
    omega
  have fit := valid.trans (Nat.mul_le_mul_left (6000000*h) target)
  unfold grid at fit
  apply le_of_mul_le_mul_left _ (by omega : 0<6000000*h)
  simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one] at scaled expense cap fit
  omega

#print axioms upper
end JSP233.Width1360Window
