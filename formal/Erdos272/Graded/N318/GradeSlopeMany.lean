module

public import Erdos272.Graded.N318.GradeSlopeCap
public import Erdos272.Graded.N339.GradeRingDense
import all Erdos272.Graded.N400.GradeEscape

@[expose] public section
namespace JSP233.GradeSlope
open StarCompletion GradeBelow APGeometry APCount41 GradeEscape
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {N c L R m : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {x : ℤ}

open StarResources30 PrivatePairExistence

private def covers (a e n : ℕ) :=
  decide (GradeSeed.valid n (a*n/1000+1) ((n+1)/2) (e*n/100))

private theorem long {a e : ℕ} (lo : 290≤N) (hi : N≤338) (hx : x∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card) (root : Shared F x (topSize N))
    (large : ∀ S∈F,x∉S → a*N<1000*S.card)
    (ae : a=265 ∧ e=390 ∨ a=435 ∧ e=215) :
    (omitted F x).card<e*N/100 := by
  have ok : (List.range' 290 49).all (covers a e)=true := by
    rcases ae with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      (iterate 8 (apply chunk 6; · as_aux_lemma => decide +kernel)
       decide +kernel)
  have valid := of_decide_eq_true (List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  rcases (omitted F x).eq_empty_or_nonempty with empty|ne
  · rw [empty,Finset.card_empty]
    rcases ae with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image _ Finset.card ne
  obtain ⟨cr,out⟩ := Finset.mem_filter.mp ht
  have h := large T (Finset.mem_filter.mp cr).1 out
  exact long_bound lo (by omega) hx law bad
    (fun U hu sm => small_root lo (by omega) law bad root U hu (by omega))
    ht least (by rcases ae with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega) (by omega) valid

private theorem forced {n t y : ℝ} (lo : 290≤n) (pay : bill n t y (5310/1000))
    (cases : 1000*t≤265*n ∧ y≤83*n/10+2 ∨ 1000*t≤435*n ∧ y≤390*n/100+2 ∨
      1000*t≤525*n ∧ y≤215*n/100+2 ∨ 1000*t≤580*n ∧ y≤n+2) : False := by
  have shift {a : ℝ} (upper : a≤58/100) (h : t≤a*n) : bill n (a*n) y (5310/1000) := by
    unfold bill at pay ⊢
    have pos := mul_le_mul_of_nonneg_right upper (show 0≤n by linarith)
    linarith only [pay,mul_nonneg (sub_nonneg.mpr h)
      (show 0≤8*(2*n-a*n-t)-24 by linarith only [pos,h,lo])]
  rcases cases with ⟨h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩
  · have p := shift (a:=265/1000) (by norm_num) (by linarith only [h])
    unfold bill at p
    linarith only [p,r,lo,sq_nonneg (n-290)]
  · have p := shift (a:=435/1000) (by norm_num) (by linarith only [h])
    unfold bill at p
    linarith only [p,r,lo,sq_nonneg (n-290)]
  · have p := shift (a:=525/1000) (by norm_num) (by linarith only [h])
    unfold bill at p
    linarith only [p,r,lo,sq_nonneg (n-290)]
  · have p := shift (a:=580/1000) (by norm_num) (by linarith only [h])
    unfold bill at p
    linarith only [p,r,lo,sq_nonneg (n-290)]

/-- The first two transitions use only the global quadratic charge.
A large common kernel also limits the crooked part by deletion. -/
theorem many (lo : 290≤N) (hi : N≤338) (hx : x∈Ground N) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F x (topSize N)) : 2≤(escapes F x).card := by
  by_contra! no
  obtain ⟨S,hs,sm⟩ := GradeDense.short58 (by omega) (by omega) hx law bad
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image _ Finset.card
    (show (Avoiders F x).Nonempty from ⟨S,hs⟩)
  have top : 1000*T.card≤580*N := by have := least S hs;omega
  have pay := pressure (by omega) (by omega) hx law bad ht (by omega)
    (Dual1310Harmonic.bound 112 5310 (show (N-1)/3≤112 by omega) (by decide +kernel))
  let A := omitted F x
  have inc : A⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have sub : A⊆Avoiders F x := fun _ h => Finset.mem_filter.mpr ⟨inc h,(Finset.mem_filter.mp h).2⟩
  have leg : Legal (Ground N) A := ⟨fun U hu => law.1 U (inc hu),
    fun U hu V hv => law.2 U (inc hu) V (inc hv)⟩
  have ker := GradeEscape.kernel leg
    (fun U hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2) sub ht (by omega)
  dsimp only at ker
  have split : (escapes F x).card+A.card=(Avoiders F x).card := by
    have eq : A=(Avoiders F x).filter fun U => ¬IsAP U := by
      ext; simp only [A,omitted,CrookedMembers,Avoiders,Finset.mem_filter];tauto
    rw [eq]; exact Finset.card_filter_add_card_filter_not _
  have lift (a) (h : a*N<1000*T.card) (U) (hu : U∈F) (out : x∉U) : a*N<1000*U.card := by
    have := least U (Finset.mem_filter.mpr ⟨hu,out⟩)
    omega
  apply forced (by exact_mod_cast lo) pay
  by_cases h265 : 265*N<1000*T.card
  swap
  · left
    have cap : A.card<flat N := few lo hi hx law bad root
    unfold flat at cap
    refine ⟨by exact_mod_cast (show 1000*T.card≤265*N by omega),?_⟩
    have e : 10*((Avoiders F x).card+((CommonKernel (Ground N) F x).card:ℝ))≤83*N+20 := by
      exact_mod_cast (show 10*((Avoiders F x).card+(CommonKernel (Ground N) F x).card)≤83*N+20 by omega)
    linarith only [e]
  by_cases h435 : 435*N<1000*T.card
  swap
  · right; left
    have cap : A.card<390*N/100 := long lo hi hx law bad root (lift _ h265) (.inl ⟨rfl,rfl⟩)
    refine ⟨by exact_mod_cast (show 1000*T.card≤435*N by omega),?_⟩
    have e : 100*((Avoiders F x).card+((CommonKernel (Ground N) F x).card:ℝ))≤390*N+200 := by
      exact_mod_cast (show 100*((Avoiders F x).card+(CommonKernel (Ground N) F x).card)≤390*N+200 by omega)
    linarith only [e]
  by_cases h525 : 525*N<1000*T.card
  swap
  · right;right;left
    have cap : A.card<215*N/100 := long lo hi hx law bad root (lift _ h435) (.inr ⟨rfl,rfl⟩)
    refine ⟨by exact_mod_cast (show 1000*T.card≤525*N by omega),?_⟩
    have e : 100*((Avoiders F x).card+((CommonKernel (Ground N) F x).card:ℝ))≤215*N+200 := by
      exact_mod_cast (show 100*((Avoiders F x).card+(CommonKernel (Ground N) F x).card)≤215*N+200 by omega)
    linarith only [e]
  have cap : A.card<N+1 := GradeRing.dense lo (by omega) law
    (fun U hu out => (lift _ h525 U hu out).le)
  exact .inr (.inr (.inr ⟨by exact_mod_cast top,by exact_mod_cast
    (show (Avoiders F x).card+(CommonKernel (Ground N) F x).card≤N+2 by omega)⟩))

end JSP233.GradeSlope
