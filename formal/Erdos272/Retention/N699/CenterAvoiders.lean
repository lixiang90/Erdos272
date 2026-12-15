module

public import Erdos272.Retention.N699.CenterRoot
public import Erdos272.Counting.N704.OutsideTriples
public import Erdos272.Counting.N900.ReachShadow

@[expose] public section

namespace JSP233.CenterAvoiders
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
  | a, b::bs => decide (4≤a ∧ a≤549 ∧ 56*b≤UniformNumeric84364.value a+2666) &&
    intervals (b+1) bs

private theorem small_pool {N : ℕ} {S : Finset ℤ} (hi : N≤2^18) (sub : S⊆Ground N)
    (bad : ¬IsAP S) (small : S.card<190) {a : ℕ} (sz : a≤S.card)
    (bs : List ℕ) (ok : intervals a bs=true) : 56*S.card≤(Pool S).card+2666 := by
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
    (bad : ¬IsAP S) (sz : 60≤S.card) : 56*(S.card:ℝ)-2666≤(Pool S).card := by
  by_cases small : S.card<190
  · have lim := small_pool (by omega) sub bad small sz
      [65,67,71,74,77,79,81,82,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,104,105,106,108,111,114,118,123,129,137,148,166,197] (by decide +kernel)
    rw [sub_le_iff_le_add]
    exact_mod_cast lim
  have big : (190:ℝ)≤S.card := by exact_mod_cast le_of_not_gt small
  linarith only [JointAvoiders.pool_margin hi sub bad (by omega),big,sq_nonneg ((S.card:ℝ)-190)]

/-- A nonempty crooked member always supplies at least one intrinsic
triple. At cardinality three the whole set supplies it. -/
theorem one_triple {N : ℕ} {S : Finset ℤ} (hi : N≤2^18) (sub : S⊆Ground N)
    (bad : ¬IsAP S) (ne : S.Nonempty) : 1≤(Pool S).card := by
  by_cases big : 4≤S.card
  · exact UniformCardPool20258.pool_floor hi sub bad (by decide : 4≤4)
      (by decide) big (by decide +kernel)
  have three : S.card=3 := by
    have h : ¬S.card≤2 := fun h => bad (nonempty_card_le_two_isAP ne h)
    omega
  apply Finset.card_pos.mpr
  refine ⟨S,mem_pool.mpr ⟨Finset.Subset.rfl,three,?_⟩⟩
  rintro ⟨P,ap,h,k⟩
  exact bad ((Finset.Subset.antisymm k h) ▸ ap)

open Width1360Window (grid)

def line (a b : ℕ) := 518*b-773-448*a

def Valid (a b : ℕ) : Prop :=
  699≤a ∧ b≤703 ∧
  grid b 1 520 0*1032+6000000*((line a b)^2+1032*(8*3186*a+b+4)) <
    6000000*520*(a*(a-1)/2+1+(a-1)/4)*1032

instance (a b : ℕ) : Decidable (Valid a b) := by unfold Valid; infer_instance

private theorem interval {N : ℕ} (lo : 699≤N) (hi : N<704) :
    ∃ a b, a≤N ∧ N≤b ∧ Valid a b :=
  by
    by_cases h699 : N=699
    · exact ⟨699,699,by omega,by omega,by decide +kernel⟩
    by_cases h700 : N=700
    · exact ⟨700,700,by omega,by omega,by decide +kernel⟩
    by_cases h701 : N=701
    · exact ⟨701,701,by omega,by omega,by decide +kernel⟩
    by_cases h702 : N=702
    · exact ⟨702,702,by omega,by omega,by decide +kernel⟩
    exact ⟨703,703,by omega,by omega,by decide +kernel⟩

private theorem quadratic {a b : ℕ} (valid : Valid a b) {s y C P : ℝ}
    (positive : 0≤s) (root : C≤s*b-(s^2+3*s)/2)
    (paid : 800/100*a*(56*s-3186) + 2*C ≤ P-520*y+b+(s+2)^2)
    (cap : 6000000*520*((a*(a-1)/2+1+(a-1)/4:ℕ):ℝ)+6000000*P ≤
      (grid b 1 520 0:ℝ)+6000000*520*(C+y)) : False := by
  have price : (grid b 1 520 0:ℝ)*1032+6000000*((line a b:ℝ)^2+1032*(8*3186*a+b+4)) <
      6000000*520*((a*(a-1)/2+1+(a-1)/4:ℕ):ℝ)*1032 := by
    exact_mod_cast valid.2.2
  have diff : 518*(b:ℝ)-773-448*a≤line a b := by
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show 518*b≤line a b+448*a+773 by unfold line;omega)
  linarith only [cap,price,paid,root,mul_le_mul_of_nonneg_right diff positive,
    sq_nonneg (516*s-(line a b:ℝ))]

/-- In a near-extremal family the minimum size of a crooked avoider controls
both the rooted count and the price paid by every avoider. -/
theorem actual_scaled_of_min {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 699 ≤ N) (hi : N < 704) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (large : ∀ S ∈ CrookedMembers F, c ∉ S → 60 ≤ S.card) :
    100*((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 800*N := by
  let H := CrookedMembers F
  let E := H.filter (fun S => c ∉ S)
  change 100*E.card ≤ 800*N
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
  have nlo : (699 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast lo
  have nhi : n ≤ 703 := by dsimp only [n]; exact_mod_cast (show N ≤ 703 by omega)
  have sl : (60 : ℝ) ≤ s := by
    dsimp only [s]
    exact_mod_cast large T (Finset.mem_filter.mp hT).1 miss
  have er : (800/100)*n ≤ (E.card : ℝ) := by
    have a : 800*n ≤ 100*(E.card:ℝ) := by dsimp only [n]; exact_mod_cast (show 800*N ≤ 100*E.card by omega)
    linarith only [a]
  let D := E.filter fun S => S.card≤T.card+2
  let G := E.filter fun S => ¬ S.card≤T.card+2
  have mass : (E.card : ℝ)*(56*s-2666)+112*G.card ≤ ∑ S ∈ E, ((Pool S).card : ℝ) := by
    have each (S) (hS : S∈E) :
        56*s-2666+(if ¬ S.card≤T.card+2 then 112 else 0)≤((Pool S).card:ℝ) := by
      have big := large S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
      have cost := price (by omega : N≤2^11) (hF.1 S (esub hS))
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2 big
      split
      · have hs : s+2≤(S.card:ℝ) := by dsimp only [s]; exact_mod_cast (show T.card+2≤S.card by omega)
        linarith only [cost,hs]
      · have hs : s ≤ (S.card : ℝ) := by dsimp only [s]; exact_mod_cast minimal S hS
        linarith only [cost,hs]
    have res := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at res
    rw [mul_comm 112]
    exact res
  let R := RootPart H c
  let X := R.filter fun S => S.card=3
  have rooted : 2*(R.card:ℝ) ≤ (∑ S∈R, ((Pool S).card:ℝ))+X.card := by
    have each (S) (hs : S∈R) : (2:ℝ)≤(Pool S).card+(if S.card=3 then 1 else 0) := by
      obtain ⟨h,hc⟩ := Finset.mem_filter.mp hs
      obtain ⟨mem,bad⟩ := Finset.mem_filter.mp h
      have one := one_triple (by omega : N≤2^18) (hF.1 S mem) bad ⟨c,hc⟩
      have three : ¬ S.card≤2 := fun h => bad (nonempty_card_le_two_isAP ⟨c,hc⟩ h)
      split
      · exact_mod_cast (show 2≤(Pool S).card+1 by omega)
      · have two := UniformCardPool20258.pool_floor (by omega : N≤2^18) (hF.1 S mem)
          bad (by decide : 4≤4) (by decide) (by omega) (by decide +kernel : 2≤UniformNumeric84364.value 4)
        rw [add_zero]
        exact_mod_cast two
    have h := Finset.sum_le_sum each
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one] at h
    rw [mul_comm 2]
    exact h
  have all : (∑ S∈R,((Pool S).card:ℝ))+(∑ S∈E,((Pool S).card:ℝ))≤∑ S∈F,((Pool S).card:ℝ) := by
    rw [show (∑ S∈R,((Pool S).card:ℝ))+(∑ S∈E,((Pool S).card:ℝ))=∑ S∈H,((Pool S).card:ℝ) from
      Finset.sum_filter_add_sum_filter_not H (fun S => c∈S) _]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) hF (esub hT) miss sz
  change ((RootPart H c).card : ℝ) ≤ s*n-(s^2+3*s)/2 at quad
  obtain ⟨a,b,al,bh,valid⟩ := interval lo hi
  have L : (a:ℝ)≤n := by dsimp only [n]; exact_mod_cast al
  have right : n≤(b:ℝ) := by dsimp only [n]; exact_mod_cast bh
  have sp : 0≤s := by positivity
  have joint := ReachShadow.aggregate al bh (le_trans (by decide : 200≤699) valid.1) (le_trans valid.2.1 (by decide : 703≤999)) 520 (by decide) hF near
  have part : (RootPart H c).card+E.card=H.card := Finset.card_filter_add_card_filter_not _
  have covered : (X.card:ℝ)≤(b:ℝ)+(s+2)^2+112*G.card := by
    by_cases crowded : N<D.card
    · have mem : D⊆E := Finset.filter_subset _ _
      have cnt := OutsideHit.triples hF (mem.trans esub) crowded
        (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp (mem hs)).1).2)
        (fun S hs => (Finset.mem_filter.mp (mem hs)).2)
        (b:=T.card+2) (fun S hs => (Finset.mem_filter.mp hs).2)
        (R:=X) (c:=c) (fun S hs => sub (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
        (fun S hs => (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2)
        (fun S hs => (Finset.mem_filter.mp hs).2)
      have cnt' : (X.card:ℝ)≤n+(s+2)^2 := by
        dsimp only [n,s]
        rw [pow_two]
        exact_mod_cast cnt
      linarith only [cnt',right,Nat.cast_nonneg (α:=ℝ) G.card]
    have sum : D.card+G.card=E.card := Finset.card_filter_add_card_filter_not (s:=E) (fun S => S.card≤T.card+2)
    have surplus : 7*n≤(G.card:ℝ) := by
      dsimp only [n]
      exact_mod_cast (show 7*N≤G.card by omega)
    have len : s≤n := by dsimp only [s,n];exact_mod_cast sz.le
    have top : n≤784 := by linarith only [nhi]
    have nn : 0≤n := by positivity
    have small : (X.card:ℝ)≤R.card := by exact_mod_cast Finset.card_filter_le R (fun S => S.card=3)
    change (R.card:ℝ)≤_ at quad
    linarith only [small,quad,sp,sq_nonneg s,sq_nonneg (s+2),surplus,right,nn,
      mul_le_mul_of_nonneg_right (len.trans top) nn]
  have pay : 800/100*(a:ℝ)*(56*s-3186) + 2*(R.card:ℝ) ≤
      (∑ S∈F,((Pool S).card:ℝ))-520*E.card+b+(s+2)^2 := by
    have h : 800/100*(a:ℝ)≤E.card := by linarith only [er,L]
    linarith only [all,rooted,mass,covered,mul_le_mul_of_nonneg_right h (show 0≤56*s-3186 by linarith only [sl])]
  refine quadratic valid sp (quad.trans (by linarith only [mul_le_mul_of_nonneg_left right sp])) pay ?_
  dsimp only [H] at part
  rw [←part] at joint
  rw [←Nat.cast_sum]
  exact_mod_cast joint

theorem actual_scaled {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 699 ≤ N) (hi : N < 704) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    100*((CrookedMembers F).filter (fun S => c ∉ S)).card ≤ 800*N := by
  apply actual_scaled_of_min lo hi hc hF near
  intro S hS miss
  obtain ⟨hSF,bad⟩ := Finset.mem_filter.mp hS
  have := CenterRoot.actual_omitter_size lo (by omega) hF near root hSF miss
  omega

theorem actual_omitted {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}
    (lo : 699 ≤ N) (hi : N < 704) (hc : c ∈ Ground N)
    (hF : Legal (Ground N) F) (near : B N ≤ F.card)
    (root : ∀ S ∈ Retained N 12 F, ¬IsAP S → c ∈ S) :
    100*(TerminalDeficit51.OmittedAvoiders N 12 F c).card ≤ 800*N := by
  apply (Nat.mul_le_mul_left 100 (Finset.card_le_card ?_)).trans (actual_scaled lo hi hc hF near root)
  intro S hS
  obtain ⟨del,miss⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSF,bad,_⟩ := Finset.mem_filter.mp del
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hSF,bad⟩,miss⟩

theorem fewer {N t : ℕ} {v : ℝ} (tn : 290≤t) (ok : 0≤v ∧ (996000000:ℝ)≤6*v*(295-3000000/(699*(t:ℝ)))*t^2)  {F A : Finset (Finset ℤ)} (lo : 699≤N) (hi : N<704)
    (legal : Legal (Ground N) F) (sub : A⊆F) (bad : ∀ S∈A, ¬IsAP S)
    (large : ∀ S∈A, t*N<1000*S.card) : (A.card:ℝ)≤v*N := by
  have law : Legal (Ground N) A := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have cap := IntrinsicTriples208.actual_capacity law
  rw [ground_card] at cap
  have bound : (∑ S∈A,((IntrinsicTriples208.Pool S).card:ℝ))≤N.choose 3 := by exact_mod_cast cap
  have mass : (A.card:ℝ)*((N:ℝ)^2*((295-3000000/(699*(t:ℝ)))*(t:ℝ)^2/1000000000))≤(N.choose 3:ℝ) := by
    rw [show (A.card:ℝ)*((N:ℝ)^2*((295-3000000/(699*(t:ℝ)))*(t:ℝ)^2/1000000000))=∑ _S∈A,(N:ℝ)^2*((295-3000000/(699*(t:ℝ)))*(t:ℝ)^2/1000000000) by simp]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro S hs
    have big := (large S hs).le
    have largeN := Nat.mul_le_mul tn lo
    have nr : (t:ℝ)*N≤1000*S.card := by exact_mod_cast big
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(t:ℝ)*N) nr 2
    have tpos : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
    have good : (699:ℝ)*t≤1000*S.card := by
      exact_mod_cast (Nat.mul_comm 699 t).le.trans ((Nat.mul_le_mul_left t lo).trans big)
    have u : 0≤(295:ℝ)-3000000/(699*(t:ℝ)) := by
      have high : (290:ℝ)≤t := by exact_mod_cast tn
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith only [high]
    have r : 3*(S.card:ℝ)≤3000/(699*(t:ℝ))*S.card^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right good (Nat.cast_nonneg (α:=ℝ) S.card)]
    have h := JointAvoiders.pool_margin (by omega : N≤2^11) (legal.1 S (sub hs)) (bad S hs) (by omega)
    rw [show (3000:ℝ)/(699*(t:ℝ))=3000000/(699*(t:ℝ))/1000 by ring] at r
    linarith only [h,r,mul_le_mul_of_nonneg_left sq u]
  have pos : (699:ℝ)≤N := by exact_mod_cast lo
  have top : (N:ℝ)≤703 := by exact_mod_cast (show N≤703 by omega)
  rw [APResidual208.cast_choose_three] at mass
  have half : (N:ℝ)*((N:ℝ)-1)*((N:ℝ)-2)≤996/1000*N^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right top (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_right pos (Nat.cast_nonneg (α:=ℝ) N),pos]
  have tp : (290:ℝ)≤t := by exact_mod_cast tn
  have vp : 0<(295:ℝ)-3000000/(699*(t:ℝ)) := by
    rw [sub_pos,div_lt_iff₀ (by linarith only [tp])]
    linarith only [tp]
  have tv : 0<(t:ℝ) := by linarith only [tp]
  have np : 0<(N:ℝ) := by linarith only [pos]
  apply le_of_mul_le_mul_right _ (show 0<(N:ℝ)^2*((295-3000000/(699*(t:ℝ)))*(t:ℝ)^2/1000000000) by positivity)
  change (A.card:ℝ)*_≤_
  linarith only [mass,half,mul_le_mul_of_nonneg_right ok.2 (show 0≤(N:ℝ)^3 by positivity)]

#print axioms fewer
#print axioms actual_scaled_of_min
#print axioms actual_scaled
#print axioms actual_omitted
end
end JSP233.CenterAvoiders
