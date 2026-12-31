module

public import Erdos272.Graded.N339.GradeStretchBill
public import Erdos272.Graded.N365.GradeBelowFrame

@[expose] public section
namespace JSP233.GradeSlope
open StarCompletion GradeBelow APGeometry APCount41 GradeEscape
open GradeRange (chunk)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {N c L R m : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ} {x : ℤ}

open GradeRing (rate enough shortfall)

def base (n : ℕ) := (n-1)/12+1

private theorem min_test (lo : 290≤N) (hi : N≤338) :
    ∃ E h,rate (topSize N+1) E h ∧
      enough N (topSize N+1) E h h (base N) 4 (base N) 0=true := by
  by_cases tiny : N<294
  · rw [show topSize N=24 by simp [topSize,tiny]]
    refine ⟨5,240,by decide +kernel,?_⟩
    have ok : (List.range' 290 4).all (fun n => enough n 25 5 240 240 (base n) 4 (base n) 0)=true :=
      by decide +kernel
    exact List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨lo,tiny⟩)
  by_cases mid : N<310
  · rw [show topSize N=26 by simp [topSize,tiny,mid]]
    refine ⟨4,249,by decide +kernel,?_⟩
    have ok : (List.range' 294 16).all (fun n => enough n 27 4 249 249 (base n) 4 (base n) 0)=true := by
      iterate 3 (apply chunk 5; · as_aux_lemma => decide +kernel)
      decide +kernel
    exact List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨by omega,mid⟩)
  rw [show topSize N=27 by simp [topSize,tiny,mid,show N<339 by omega]]
  refine ⟨4,266,by decide +kernel,?_⟩
  have ok : (List.range' 310 29).all (fun n => enough n 28 4 266 266 (base n) 4 (base n) 0)=true := by
    iterate 5 (apply chunk 5; · as_aux_lemma => decide +kernel)
    decide +kernel
  exact List.all_eq_true.mp ok N (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

/-- All short members use the same root, including progressions of stride
at least twelve. The transversal need not be a crooked member. -/
theorem initial (lo : 290≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F x (topSize N)) :
    ∀ S∈F,x∉S → base N<S.card := by
  intro S hs out
  by_contra! cost
  obtain ⟨E,h,fee,ok⟩ := min_test lo hi
  have lim : 24≤topSize N ∧ topSize N≤27 := by unfold topSize; split_ifs <;> omega
  have := shortfall lo (by omega) law bad
    (fun U hu sm => small_root lo (by omega) law bad root U hu (by omega))
    hs out cost hs out cost (by omega) (by omega)
    (fun U hu => Nat.lt_of_not_ge fun sm => (Finset.mem_filter.mp hu).2
      (root U (Finset.mem_filter.mp hu).1 sm)) fee ok
  omega

theorem strides (lo : 290≤N) (hi : N≤338) (law : Legal (Ground N) F)
    (bad : B N<F.card) (root : Shared F x (topSize N)) :
    ∀ S∈F,IsAP S → x∉S → Step S≤11 := by
  intro S hs ap out
  obtain ⟨_,b,rep⟩ := actual_step ap
  have span := apAt_card_span (N:=(N:ℤ)) rep (isAP_nonempty ap)
    (by rw [←StarBoundConcrete30.ground_eq_Icc]; exact law.1 S hs)
  have big := initial lo hi law bad root S hs out
  unfold base at big
  by_contra! high
  have prod := mul_le_mul_of_nonneg_right (show (12:ℤ)≤Step S by omega)
    (show 0≤(S.card:ℤ)-1 by omega)
  omega

end JSP233.GradeSlope
