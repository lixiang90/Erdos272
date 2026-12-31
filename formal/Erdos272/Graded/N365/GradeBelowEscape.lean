module

public import Erdos272.Graded.N365.GradeBelowCount

@[expose] public section
namespace JSP233.GradeBelow
open StarCompletion PrivatePairExistence SparseSmall39 GradeEscape StarResources30
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem shortage {n t j y : ℝ} (lo : 310≤n) (tiny : 5*t≤n)
    (low : j≤n*(n-275)/100) (pay : bill n t y (5600/1000))
    (loss : t≤35 ∧ y≤j+13*n+t ∨ y≤j+8*n+t) : False := by
  unfold bill at pay
  rcases loss with ⟨small,h⟩|h
  · have prod := mul_nonneg (sub_nonneg.mpr small)
      (show 0≤16*n-8*(35+t)+92 by linarith only [lo,small])
    linarith only [prod,lo,sq_nonneg (n-310),low,pay,h]
  have prod := mul_nonneg (show 0≤n/5-t by linarith only [tiny])
    (show 0≤16*n-8*(n/5+t)+92 by linarith only [lo,tiny])
  linarith only [prod,lo,sq_nonneg (n-310),low,pay,h]

variable {N : ℕ} {F : Finset (Finset ℤ)} {c : ℤ}

private theorem reorder : GradeFresh.crooked F c=omitted F c := by
  ext S
  simp only [GradeFresh.crooked,omitted,Avoiders,CrookedMembers,Finset.mem_filter]
  tauto

/-- The APs alone must pay the entire short-avoider quota. Otherwise
there is a crooked omitter below N/5, where the degree loss exceeds
the available crooked population and the common kernel together. -/
theorem progressions (lo : 310≤N) (hi : N≤399) (hc : c∈Ground N)
    (law : Legal (Ground N) F) (bad : B N<F.card) (root : Shared F c (topSize N)) :
    N*(N-275)<100*(escapes F c).card := by
  by_contra! few
  let v := (N+4)/5
  have need := GradeFresh.count (v:=v) (by omega) hi hc law bad
    (by unfold v; omega) (by unfold v; omega)
  obtain ⟨S,hs⟩ := Finset.card_pos.mp (show 0<(GradeFresh.early F c v).card by omega)
  obtain ⟨mem,below⟩ := Finset.mem_filter.mp hs
  rw [reorder] at mem
  obtain ⟨T,ht,least⟩ := Finset.exists_min_image (omitted F c) Finset.card ⟨S,mem⟩
  have tiny : 5*T.card≤N := by have := least S mem; unfold v at below; omega
  have out : T∈Avoiders F c := (Finset.mem_filter.mp (reorder.symm ▸ ht :
    T∈GradeFresh.crooked F c)).1
  have cost := pressure (by omega) (by omega) hc law bad out (by omega)
    (Dual1310Harmonic.bound 142 5600 (show (N-1)/3≤142 by omega) (by decide +kernel))
  have bound := count (by omega) hi hc law bad root
  have ker : (CommonKernel (Ground N) F c).card≤T.card :=
    Finset.card_le_card (fun _ hx => (Finset.mem_filter.mp hx).2 T out)
  have part : (escapes F c).card+(omitted F c).card=(Avoiders F c).card := by
    rw [←reorder]
    exact Finset.card_filter_add_card_filter_not _
  have low : ((escapes F c).card:ℝ)≤N*((N:ℝ)-275)/100 := by
    have h : (100:ℝ)*(escapes F c).card≤N*(((N-275:ℕ):ℝ)) := by exact_mod_cast few
    rw [Nat.cast_sub (by omega : 275≤N),Nat.cast_ofNat] at h
    linarith only [h]
  apply shortage (by exact_mod_cast lo) (by exact_mod_cast tiny) low cost
  by_cases sm : T.card≤35
  · have cheap : factor N≤13 := by unfold factor; split_ifs <;> omega
    have less := bound.1.trans_le (Nat.mul_le_mul_right N cheap)
    exact .inl ⟨by exact_mod_cast sm,by exact_mod_cast
      (show (Avoiders F c).card+(CommonKernel (Ground N) F c).card≤
        (escapes F c).card+13*N+T.card by omega)⟩
  have cheap : tailCap N≤8*N := by
    unfold tailCap
    split_ifs <;> omega
  have less := (bound.2 (fun U hu => by have := least U hu; omega)).trans_le cheap
  exact .inr (by exact_mod_cast
    (show (Avoiders F c).card+(CommonKernel (Ground N) F c).card≤
      (escapes F c).card+8*N+T.card by omega))

end JSP233.GradeBelow
