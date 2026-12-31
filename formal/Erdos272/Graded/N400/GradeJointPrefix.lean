module

public import Erdos272.Graded.N400.GradeFresh
public import Erdos272.Graded.N400.GradeChargeAP
import all Erdos272.Graded.N400.GradeFresh

@[expose] public section
namespace JSP233.GradeFresh
open StarCompletion StarResources30 PrivatePairExistence IntrinsicTriples208
open GradeEscape ShortTransversal20258
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

/-- Debit the AP shadow before spending the remaining triples.
Here f is the saving guaranteed by the shadow at weight h. -/
theorem joint {s h f : ℕ} (lo : 62≤N) (hi : N≤698) (law : Legal (Ground N) F)
    (counter : B N<F.card) (big : 36≤s) (top : s+2≤N) (hp : (N+1)/2≤h)
    (fit : CenterFill.fits N N 1 h 0 f) {T : Finset ℤ} (ht : T∈Avoiders F c) (le : T.card≤s) :
    (((s:ℝ)-4)^2/2-h)*(crooked F c).card+used (outside F c s)+f ≤
      h*rootPrice N s + ((s:ℝ)-4)^2/2*((early F c s).card+0.33*N) := by
  have shadow := GradeBlank.shadow (k:=1) (p:=0) (h:=h) (by omega : 1≤N) le_rfl law lo law
    (by omega) (fun _ two => two)
  have budget : used F+f≤h*(CrookedMembers F).card := by
    have near := Nat.mul_le_mul_left (6000000*h) counter.le
    unfold CenterFill.fits at fit
    rw [B,Nat.choose_two_right] at near
    unfold used
    simp only [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one,Nat.zero_mul] at shadow near fit
    rw [Nat.mul_assoc 6000000 h (CrookedMembers F).card] at shadow
    omega
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp ht
  have rooted := (MixedOmitter20258.actual_quadratic (by omega : 2≤N) law mem out
    (by omega)).trans (rootPrice_mono le top)
  have eq : Avoiders (CrookedMembers F) c=crooked F c := by
    ext S; simp only [crooked,Avoiders,CrookedMembers,Finset.mem_filter]; tauto
  have part := root_avoider_card_partition (CrookedMembers F) c
  rw [eq] at part
  have total : ((CrookedMembers F).card:ℝ)≤rootPrice N s+(crooked F c).card := by
    linarith only [rooted,show ((RootPart (CrookedMembers F) c).card:ℝ)+(crooked F c).card=
      (CrookedMembers F).card by exact_mod_cast (by omega :
        (RootPart (CrookedMembers F) c).card+(crooked F c).card=(CrookedMembers F).card)]
  linarith only [balance (c:=c) hi law big,correction N big,
    mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α:=ℝ) h),
    show (used F:ℝ)+f≤h*(CrookedMembers F).card by exact_mod_cast budget]

private def weight (n : ℕ) := 7*n/10
private def fee (n : ℕ) :=
  let h := weight n
  h*(36*n-702)+1088*n-(512-h)*(17*n-1170)

private def test (l : ℕ) := (List.range' l 20).all fun n =>
  decide (CenterFill.fits n n 1 (weight n) 0 (fee n))

private theorem fit (lo : 300≤N) (hi : N≤399) : CenterFill.fits N N 1 (weight N) 0 (fee N) := by
  have block {l : ℕ} (a : l≤N) (b : N<l+20) (ok : test l=true) :
      CenterFill.fits N N 1 (weight N) 0 (fee N) :=
    of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨a,b⟩))
  by_cases a : N<320
  · exact block (l:=300) lo a (by decide +kernel)
  by_cases b : N<340
  · exact block (l:=320) (by omega) b (by decide +kernel)
  by_cases d : N<360
  · exact block (l:=340) (by omega) d (by decide +kernel)
  by_cases e : N<380
  · exact block (l:=360) (by omega) e (by decide +kernel)
  exact block (l:=380) (by omega) (by omega) (by decide +kernel)

/-- Subtract the value at 36. After factoring out s-36 and its square,
both remaining terms are nonnegative for 36 ≤ s ≤ n/5. -/
private theorem endpoint {s : ℕ} (lo : 300≤N) (hi : N≤399) (big : 36≤s) (sm : 5*s≤N) :
    (17/8:ℝ)*N*(((s:ℝ)-4)^2/2)+weight N*rootPrice N s ≤
      fee N + (((s:ℝ)-4)^2/2-weight N)*(17*(N:ℝ)-32.5*s) := by
  let h := weight N
  have cap : h≤280 := by unfold h weight; omega
  have base : (h:ℝ)*(36*N-702)+1088*N≤fee N+(512-h)*(17*N-1170) := by
    have p : h*(36*N-702)+1088*N≤fee N+(512-h)*(17*N-1170) := by
      change h*(36*N-702)+1088*N≤
        h*(36*N-702)+1088*N-(512-h)*(17*N-1170)+(512-h)*(17*N-1170)
      omega
    have r : (h:ℝ)*((36*N-702:ℕ):ℝ)+1088*N≤fee N+((512-h:ℕ):ℝ)*((17*N-1170:ℕ):ℝ) :=
      by exact_mod_cast p
    rw [Nat.cast_sub (by omega : 702≤36*N),Nat.cast_sub (by omega : h≤512),
      Nat.cast_sub (by omega : 1170≤17*N)] at r
    push_cast at r
    exact r
  have hn : (300:ℝ)≤N := by exact_mod_cast lo
  have hs : (36:ℝ)≤s := by exact_mod_cast big
  have sn : 5*(s:ℝ)≤N := by exact_mod_cast sm
  have first : 0≤476*(N:ℝ)-54080-h*(N-70:ℝ) := by
    linarith only [hn,mul_nonneg (show 0≤280-(h:ℝ) from sub_nonneg.mpr
      (show (h:ℝ)≤280 by exact_mod_cast cap)) (show 0≤(N:ℝ)-70 by linarith only [hn])]
  have second : 0≤7.4375*(N:ℝ)-1625+0.5*h-16.25*(s-36:ℝ) := by
    linarith only [hn,sn,Nat.cast_nonneg (α:=ℝ) h]
  unfold rootPrice
  unfold h at *
  linarith only [base,mul_nonneg (sub_nonneg.mpr hs) first,mul_nonneg (sq_nonneg ((s:ℝ)-36)) second]

/-- When few APs avoid the root, first find an avoider below n/5.
Apply the shadow at the larger of 36 and the observed minimum.
All private triples outside the long crooked tail remain charged. -/
theorem thirtySix (lo : 300≤N) (hi : N≤399) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (counter : B N<F.card)
    (few : (escapes F c).card≤target N) :
    768*N+used (outside F c 36)<512*(early F c 36).card := by
  let E := crooked F c
  let J := (escapes F c).card
  let K := (CommonKernel (Ground N) F c).card
  have small := count (v:=(N+4)/5) lo hi hc law counter (by omega) (by omega)
  have weak : 100*(escapes F c).card≤N*(N-275) := by
    unfold target at few
    have sub : ((N-275:ℕ):ℝ)=(N:ℝ)-275 := by rw [Nat.cast_sub (by omega : 275≤N),Nat.cast_ofNat]
    exact_mod_cast (show 100*((escapes F c).card:ℝ)≤N*((N-275:ℕ):ℝ) by
      rw [sub]; linarith only [few])
  rw [Nat.mul_add] at small
  obtain ⟨V,hV⟩ := Finset.card_pos.mp (show 0<(early F c ((N+4)/5)).card by omega)
  obtain ⟨eV,len⟩ := Finset.mem_filter.mp hV
  have av : V∈Avoiders F c := (Finset.mem_filter.mp eV).1
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image (Avoiders F c) Finset.card ⟨V,av⟩
  have top := least V av
  let s := max 36 T.card
  have big : 36≤s := le_max_left _ _
  have le : T.card≤s := le_max_right _ _
  have sm : 5*s≤N := by unfold s; omega
  have hn : (300:ℝ)≤N := by exact_mod_cast lo
  have sn : 5*(s:ℝ)≤N := by exact_mod_cast sm
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have supply : 17*(N:ℝ)-32.5*s-0.2*N ≤ E.card := by
    have k : K≤T.card := Finset.card_le_card (show CommonKernel (Ground N) F c⊆T from fun x h =>
      (Finset.mem_filter.mp h).2 T ht)
    have floor := pressure (by omega) (by omega) hc law counter ht (by omega)
      (Dual1310Harmonic.bound 142 5600 (show (N-1)/3≤142 by omega) (by decide +kernel))
    have data := scale (s:=s) hn (by exact_mod_cast le) (Nat.cast_nonneg _)
      (by linarith only [sn,hn]) floor
    have part : J+E.card=(Avoiders F c).card := Finset.card_filter_add_card_filter_not _
    change (J:ℝ)≤target N at few
    have bound : ((Avoiders F c).card:ℝ)+K-target N≤E.card+0.2*N := by
      rw [←part,Nat.cast_add]
      linarith only [few,sn,show (K:ℝ)≤s by exact_mod_cast k.trans le]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by linarith only [hn])
    linarith only [data,mul_le_mul_of_nonneg_left bound nn,
      sq_nonneg ((s:ℝ)-0.2*N),mul_le_mul_of_nonneg_left sn nn,sq_nonneg (N:ℝ)]
  have cost := joint (by omega) (by omega) law counter big (by omega)
    (by unfold weight; omega) (fit lo hi) ht le
  have wide := endpoint lo hi big sm
  let g := ((s:ℝ)-4)^2/2
  have pos : 512≤g := by
    have r : (36:ℝ)≤s := by exact_mod_cast big
    unfold g; linarith only [sq_nonneg ((s:ℝ)-36),r]
  have paid := mul_le_mul_of_nonneg_left supply (show 0≤g-weight N by
    have lim : (weight N:ℝ)≤280 := by exact_mod_cast (show weight N≤280 by unfold weight; omega)
    linarith only [pos,lim])
  have strict : 1.5*N*g+used (outside F c s)<g*(early F c s).card := by
    have extra : 0<(N:ℝ)*g := mul_pos (by linarith only [hn]) (by linarith only [pos])
    have w := mul_nonneg nn (Nat.cast_nonneg (α:=ℝ) (weight N))
    unfold g at *
    unfold E at paid
    linarith only [cost,wide,paid,extra,w]
  have same : s=36 := by
    by_contra no
    have zero : early F c s=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨mem,sz⟩ := Finset.mem_filter.mp hs
      have := least S (Finset.mem_filter.mp mem).1
      unfold s at no sz
      omega
    rw [zero,Finset.card_empty,Nat.cast_zero,mul_zero] at strict
    have : 0≤g := by linarith only [pos]
    exact strict.not_ge (by positivity)
  unfold g at strict
  rw [same,Nat.cast_ofNat] at strict
  exact_mod_cast (show 768*(N:ℝ)+used (outside F c 36)<512*(early F c 36).card by
    linarith only [strict])

end
end JSP233.GradeFresh
