module

public import Erdos272.Retention.N950.MarginRoot
public import Erdos272.Counting.N950.MarginShadow

@[expose] public section

namespace JSP233.MarginAvoiders
open StarCompletion APGeometry PrivatePairExistence DenseDeletion40 IntrinsicTriples208
open PureSource208 SourceBridge208 CoreUnionSource200000 MixedCore200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

open SieveConstants88404
set_option maxHeartbeats 3300000
set_option maxRecDepth 32000

private def intervals : ℕ → List ℕ → Bool
  | a, [] => decide (190≤a)
  | a, b::bs => decide (4≤a ∧ a≤549 ∧ 84*b≤UniformNumeric84364.value a+5950) &&
    intervals (b+1) bs

private theorem small_pool {N : ℕ} {S : Finset ℤ} (hi : N≤2^18) (sub : S⊆Ground N)
    (bad : ¬IsAP S) (small : S.card<190) {a : ℕ} (sz : a≤S.card)
    (bs : List ℕ) (ok : intervals a bs=true) : 84*S.card≤(Pool S).card+5950 := by
  induction bs generalizing a with
  | nil => simp only [intervals,decide_eq_true_eq] at ok; omega
  | cons b bs ih =>
    simp only [intervals,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases low : S.card≤b
    · have lim := UniformCardPool20258.pool_floor hi sub bad ok.1.1 ok.1.2.1 sz le_rfl
      omega
    exact ih (by omega) ok.2

/-- A supporting line near the critical size avoids requiring a
uniform quadratic improvement all the way to the largest sizes. -/
private theorem price {N : ℕ} {S : Finset ℤ} (hi : N≤2^11) (sub : S⊆Ground N)
    (bad : ¬IsAP S) (sz : 81≤S.card) : 84*(S.card:ℝ)-5950≤(Pool S).card := by
  by_cases small : S.card<190
  · have lim := small_pool (by omega) sub bad small sz
      [85,96,104,109,113,116,119,121,123,125,126,128,130,132,133,134,135,136,137,138,140,
       141,142,143,144,145,146,147,148,150,152,154,156,158,161,164,167,171,176,182,190] (by decide +kernel)
    rw [sub_le_iff_le_add]
    exact_mod_cast lim
  have big : (190:ℝ)≤S.card := by exact_mod_cast le_of_not_gt small
  linarith only [JointAvoiders.pool_margin hi sub bad (by omega),big,sq_nonneg ((S.card:ℝ)-190)]

open Width1360Window (grid)

def line (a b : ℕ) := 200*720*b-300*720-168*738*a

def Valid (a b : ℕ) : Prop :=
  950≤a ∧ b≤999 ∧
  grid b 1 720 0*(80000*720)+6000000*((line a b)^2+800*720*6670*738*a) <
    6000000*720*(a*(a-1)/2+1+(a-1)/4)*(80000*720)

instance (a b : ℕ) : Decidable (Valid a b) := by unfold Valid; infer_instance

private def good : ℕ → List ℕ → Bool
  | j,[] => decide (1000≤j)
  | j,b::bs => decide (Valid j b) && good (b+1) bs

private theorem cover {j N : ℕ} (lo : j≤N) (hi : N<1000) (bs : List ℕ)
    (ok : good j bs=true) : ∃ a b, a≤N ∧ N≤b ∧ Valid a b := by
  induction bs generalizing j with
  | nil => simp only [good,decide_eq_true_eq] at ok; omega
  | cons b bs ih =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases stop : N≤b
    · exact ⟨j,b,lo,stop,ok.1⟩
    exact ih (by omega) ok.2

private theorem interval {N : ℕ} (lo : 950≤N) (hi : N<1000) :
    ∃ a b, a≤N ∧ N≤b ∧ Valid a b :=
  cover lo hi [950,951,952,953,954,955,956,957,958,959,960,961,962,963,964,965,966,967,968,969,
    970,971,972,973,974,975,976,977,978,980,981,982,984,985,987,988,990,991,992,993,994,996,
    998,999] (by decide +kernel)

/-- Maximize over the real minimum size in a single square. -/
private theorem quadratic {a b : ℕ} (valid : Valid a b) {s y C P : ℝ}
    (positive : 0≤s) (root : C≤s*b-(s^2+3*s)/2)
    (paid : 738/100*a*(84*s-6670) ≤ P-720*y)
    (cap : 6000000*720*((a*(a-1)/2+1+(a-1)/4:ℕ):ℝ)+6000000*P ≤
      (grid b 1 720 0:ℝ)+6000000*720*(C+y)) : False := by
  have price : (grid b 1 720 0:ℝ)*(80000*720)+6000000*((line a b:ℝ)^2+800*720*6670*738*a) <
      6000000*720*((a*(a-1)/2+1+(a-1)/4:ℕ):ℝ)*(80000*720) := by
    exact_mod_cast valid.2.2
  have diff : 200*720*(b:ℝ)-300*720-168*738*a≤line a b := by
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show 200*720*b≤line a b+168*738*a+300*720 by unfold line;omega)
  linarith only [cap,price,paid,root,mul_le_mul_of_nonneg_right diff positive,
    sq_nonneg (200*720*s-(line a b:ℝ))]

/-- In a near-extremal family the minimum size of a crooked avoider controls
both the rooted count and the price paid by every avoider. -/
theorem actual_scaled_of_min {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 950 ≤ N) (hi : N < 1000) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (large : ∀ S ∈ CrookedMembers F, c ∉ S → 81 ≤ S.card) :
    100*((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 738*N := by
  let H := CrookedMembers F
  let E := H.filter (fun S => c ∉ S)
  change 100*E.card ≤ 738*N
  by_contra many
  have ne : E.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T,hT,minimal⟩ := Finset.exists_min_image E Finset.card ne
  have sub : H ⊆ F := Finset.filter_subset _ _
  have esub : E ⊆ F := (Finset.filter_subset _ _).trans sub
  have miss := (Finset.mem_filter.mp hT).2
  have proper : T ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨hF.1 T (esub hT),fun he => miss (he ▸ hc)⟩
  have sz : T.card < N := by simpa only [ground_card] using Finset.card_lt_card proper
  let s : ℝ := T.card
  let n : ℝ := N
  have nlo : (950 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast lo
  have nhi : n ≤ 999 := by dsimp only [n]; exact_mod_cast (show N ≤ 999 by omega)
  have sl : (81 : ℝ) ≤ s := by
    dsimp only [s]
    exact_mod_cast large T (Finset.mem_filter.mp hT).1 miss
  have er : (738/100)*n ≤ (E.card : ℝ) := by
    have a : 738*n ≤ 100*(E.card:ℝ) := by dsimp only [n]; exact_mod_cast (show 738*N ≤ 100*E.card by omega)
    linarith only [a]
  have mass : (E.card : ℝ)*(84*s-5950) ≤ ∑ S ∈ F, ((Pool S).card : ℝ) := calc
    _ = ∑ _S ∈ E, (84*s-5950) := by simp [mul_sub]
    _ ≤ ∑ S ∈ E, ((Pool S).card : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      have hs : s ≤ (S.card : ℝ) := by dsimp only [s]; exact_mod_cast minimal S hS
      have big := large S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      have cost := price (by omega : N≤2^11) (hF.1 S (esub hS))
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 big
      linarith only [cost,hs]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg esub (fun _ _ _ => by positivity)
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF (esub hT) miss sz
  change ((RootPart H c).card : ℝ) ≤ s*n-(s^2+3*s)/2 at quad
  obtain ⟨a,b,al,bh,valid⟩ := interval lo hi
  have L : (a:ℝ)≤n := by dsimp only [n]; exact_mod_cast al
  have R : n≤(b:ℝ) := by dsimp only [n]; exact_mod_cast bh
  have sp : 0≤s := by positivity
  have joint := MarginShadow.aggregate al bh valid.1 valid.2.1 720 (by decide) hF near
  have part : (RootPart H c).card+E.card=H.card := Finset.card_filter_add_card_filter_not _
  have pay : 738/100*(a:ℝ)*(84*s-6670) ≤ (∑ S∈F,((Pool S).card:ℝ))-720*E.card := by
    have h : 738/100*(a:ℝ)≤E.card := by linarith only [er,L]
    linarith only [mass,mul_le_mul_of_nonneg_right h (show 0≤84*s-6670 by linarith only [sl])]
  refine quadratic valid sp (quad.trans (by linarith only [mul_le_mul_of_nonneg_left R sp])) pay ?_
  dsimp only [H] at part
  rw [←part] at joint
  rw [←Nat.cast_sum]
  exact_mod_cast joint

theorem actual_scaled {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 950 ≤ N) (hi : N < 1000) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    100*((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 738*N := by
  apply actual_scaled_of_min lo hi hc hF near
  intro S hS miss
  obtain ⟨hSF,bad⟩ := Finset.mem_filter.mp hS
  have := MarginRoot.actual_omitter_size lo (by omega) hF near root hSF miss
  omega

theorem actual_omitted {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 950 ≤ N) (hi : N < 1000) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    100*(TerminalDeficit51.OmittedAvoiders N 12 F c).card ≤ 738*N := by
  apply (Nat.mul_le_mul_left 100 (Finset.card_le_card ?_)).trans (actual_scaled lo hi hc hF near root)
  intro S hS
  obtain ⟨del,miss⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSF,bad,_⟩ := Finset.mem_filter.mp del
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSF,bad⟩,miss⟩

theorem fewer {N t : ℕ} {v : ℝ} (tn : 318≤t) (ok : 0≤v ∧ (1000000000:ℝ)≤1710*v*t^2)  {F A : Finset (Finset ℤ)} (lo : 950≤N) (hi : N<2^11)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, t*N<1000*S.card) : (A.card:ℝ)≤v*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*(285*(t:ℝ)^2/1000000000))≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*(285*(t:ℝ)^2/1000000000))=∑ _S∈A,(N:ℝ)^2*(285*(t:ℝ)^2/1000000000) by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have largeN := Nat.mul_le_mul tn lo
    have nr : (t:ℝ)*N≤1000*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(t:ℝ)*N) nr 2
    have ht : (302:ℝ)≤S.card := by exact_mod_cast (show 302≤S.card by omega)
    have h := JointAvoiders.pool_margin (by omega : N≤2^11) (legal.1 S (sub hs)) (bad S hs) (by omega)
    nlinarith only [sq,h,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) S.card)]
  have pos : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rw [APResidual208.cast_choose_three] at mass
  have cube := mul_le_mul_of_nonneg_right pos (sq_nonneg (N:ℝ))
  have tv : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have vp := ok.1
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2*(285*(t:ℝ)^2/1000000000) by positivity)
  change (A.card:ℝ)*_≤_
  nlinarith only [mass,cube,pos,mul_le_mul_of_nonneg_right ok.2 (show 0≤(N:ℝ)^3 by positivity)]

#print axioms fewer
#print axioms actual_scaled_of_min
#print axioms actual_scaled
#print axioms actual_omitted
end
end JSP233.MarginAvoiders
