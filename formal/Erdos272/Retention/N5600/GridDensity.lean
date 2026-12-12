module

public import Erdos272.Retention.N5600.GridProfile
public import Erdos272.Counting.N5600.GridTight
public import Erdos272.Retention.N10000.SpacingDensity

@[expose] public section
namespace JSP233.GridDensity
open StarCompletion APGeometry APCount41 APPrepare49 DenseDeletion40 PrivatePairExistence
open scoped Classical
noncomputable section
set_option autoImplicit false

private theorem price_mono {n s u : ℝ} (su : s ≤ u) (up : s+u+3 ≤ 2*n) :
    s*n-(s^2+3*s)/2 ≤ u*n-(u^2+3*u)/2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr su) (sub_nonneg.mpr up)]

/-- The cost as a function of c is convex. At c=0 we pay a product of
fringes, and at c=L the new height bound suffices. -/
private theorem cost_at_root {l b c u v : ℝ} (l0 : 0≤l) (b0 : 0≤b)
    (c0 : 0≤c) (cl : c≤l) (left : l≤u) (span : l+b≤v) :
    let debt := (5/2)*(l-c)*(b+1)+(79/50)*c^2+254*c
    l*b≤v^2/4 ∧ (debt≤(79/50)*u^2+254*u ∨ debt≤(5/8)*v^2+(5/2)*u) := by
  have sq := pow_le_pow_left₀ (add_nonneg l0 b0) span 2
  have fringe : l*b≤v^2/4 := by nlinarith only [sq,sq_nonneg (l-b)]
  have chord := mul_nonneg c0 (sub_nonneg.mpr cl)
  refine ⟨fringe,?_⟩
  by_cases h : 0 ≤ (79/50)*l+254-(5/2)*(b+1)
  · have up := mul_nonneg h (sub_nonneg.mpr cl)
    left
    nlinarith only [up,chord,pow_le_pow_left₀ l0 left 2,left]
  · have down := mul_nonpos_of_nonneg_of_nonpos c0 (le_of_not_ge h)
    right
    nlinarith only [down,chord,fringe,left]

set_option maxHeartbeats 450000 in
theorem initial {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 5600 ≤ N) (hi : N < 2^13) (g : RootModel291012.Start N c L R F P T)
    (left : (L : ℝ) ≤ 265*N/1000) (width : (L : ℝ)+((N : ℝ)-R) ≤ 447*N/1000) :
    ∀ S ∈ F, (c:ℤ)∉S → 175*N < 500*S.card ∧ ((L:ℝ)≤251*N/1000 → (L:ℝ)+((N:ℝ)-R)≤424*N/1000 → 44*N < 100*S.card) := by
  have initial' (S) (hs : S∈F) (miss : (c:ℤ)∉S) : 175*N<500*S.card := by
    have nlo : (5600 : ℝ) ≤ N := by exact_mod_cast lo
    have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
      ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
    have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
    have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
    unfold ShortTransversal20258.rootPrice at quad
    have obs := (GridObstruction.actual (by omega) hi g.root_mem g.legal g.near_card g.root).1
    have q := RowRoot.actual_progressions 11 (14/25) (Or.inl ⟨rfl,rfl⟩) g
      (fun _ hs ap miss => GridRoot.actual_step_le_eleven lo (by omega) g.legal g.near_card g.root hs ap miss)
    have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
    have cost {u v : ℝ} := cost_at_root (u:=u) (v:=v) (Nat.cast_nonneg L) (sub_nonneg.mpr rn)
      (Nat.cast_nonneg c) (show (c:ℝ)≤L by exact_mod_cast g.root_left.le)
    have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
    have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
    by_contra! h
    have small : 500*(S.card:ℝ)≤175*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=175*(N:ℝ)/500) (n:=(N:ℝ))
      (by linarith only [small]) (by linarith only [small,nlo])
    obtain ⟨cross,e|e⟩ := cost left width <;>
      nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]
  have steps (S) (hs : S∈F) (ap : IsAP S) (miss : (c:ℤ)∉S) : Step S≤2 := by
    have size := initial' S hs miss
    have ne := isAP_nonempty ap
    have sub := g.legal.1 S hs
    have low := (mem_ground N _).mp (sub (low_spec ne).1)
    have high := (mem_ground N _).mp (sub (high_spec ne).1)
    have span := (ShortAP208.actual_root_position sub ap (by omega) (low_spec ne).1).2.2.2
    by_contra h
    have three : (3 : ℤ) ≤ Step S := by exact_mod_cast (by omega : 3 ≤ Step S)
    have bound := mul_le_mul_of_nonneg_left three (Int.natCast_nonneg (S.card-1))
    omega
  intro S hs miss
  have nlo : (5600:ℝ)≤N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := (GridObstruction.actual lo hi g.root_mem g.legal g.near_card g.root).1
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cost {u v : ℝ} := cost_at_root (u:=u) (v:=v) (Nat.cast_nonneg L) (sub_nonneg.mpr rn)
    (Nat.cast_nonneg c) cl
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨initial' S hs miss,?_⟩
  · intro narrow span
    have q := RowRoot.actual_progressions 2 (1/4) (Or.inr ⟨rfl,rfl⟩) g steps
    by_contra! h
    have small : 100*(S.card:ℝ)≤44*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=44*(N:ℝ)/100) (n:=(N:ℝ))
      (by linarith only [small]) (by linarith only [small,nlo])
    obtain ⟨cross,e|e⟩ := cost narrow span <;>
      nlinarith only [obs,quad,pay,q,nlo,nn,e,cross,width,cl]

theorem half {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 5600 ≤ N) (hi : N < 2^13) (g : RootModel291012.Start N c L R F P T)
    (width : (L : ℝ)+((N : ℝ)-R) ≤ 405*N/1000)
    (tight : 12*(N:ℝ)≤100*c → (L:ℝ)≤231*N/1000 ∧ (L:ℝ)+((N:ℝ)-R)≤390*N/1000)
    (large : ∀ S∈F, (c:ℤ)∉S → 44*N<100*S.card) :
    ∀ S∈F, (c:ℤ)∉S → N+1<2*S.card := by
  have steps (S) (hs : S∈F) (ap : IsAP S) (miss : (c:ℤ)∉S) : Step S≤2 := by
    have size := large S hs miss
    have ne := isAP_nonempty ap
    have sub := g.legal.1 S hs
    have low := (mem_ground N _).mp (sub (low_spec ne).1)
    have high := (mem_ground N _).mp (sub (high_spec ne).1)
    have span := (ShortAP208.actual_root_position sub ap (by omega) (low_spec ne).1).2.2.2
    by_contra h
    have three : (3 : ℤ) ≤ Step S := by exact_mod_cast (by omega : 3 ≤ Step S)
    have bound := mul_le_mul_of_nonneg_left three (Int.natCast_nonneg (S.card-1))
    omega
  intro S hs miss
  have nlo : (5600:ℝ)≤N := by exact_mod_cast lo
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  obtain ⟨obs,alt,_⟩ := GridObstruction.actual lo hi g.root_mem g.legal g.near_card g.root
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have cost {u v : ℝ} := cost_at_root (u:=u) (v:=v) (Nat.cast_nonneg L) (sub_nonneg.mpr rn)
    (Nat.cast_nonneg c) cl
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  have q := RowRoot.actual_progressions 2 (1/4) (Or.inr ⟨rfl,rfl⟩) g steps
  by_contra! h
  have small : 2*(S.card:ℝ)≤N+1 := by exact_mod_cast h
  have pay := price_mono (s:=(S.card:ℝ)) (u:=((N:ℝ)+1)/2) (n:=(N:ℝ))
    (by linarith only [small]) (by linarith only [small,nlo])
  by_cases far : 12*(N:ℝ)≤100*c
  · obtain ⟨left,span⟩ := tight far
    have price := GridTight.bound lo g steps large
    obtain ⟨_,e|e⟩ := cost left span <;>
      nlinarith only [obs,quad,pay,price,nlo,nn,e]
  -- Near the boundary, square the net available span after removing c.
  have sq := pow_le_pow_left₀
    (show 0≤(5/4)*((L:ℝ)+(N-R))-c by linarith only [rn,cl,Nat.cast_nonneg (α:=ℝ) L])
    (show (5/4)*((L:ℝ)+(N-R))-c ≤ (5/4)*(405*N/1000)-c by linarith only [width]) 2
  have chord := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c)
    (show 0≤12*(N:ℝ)-100*c by linarith only [far])
  have cn := mul_le_mul_of_nonneg_left nlo (Nat.cast_nonneg (α:=ℝ) c)
  nlinarith only [alt,quad,pay,q,nlo,nn,width,sq,sq_nonneg ((5/4)*((L:ℝ)-((N:ℝ)-R))-c),chord,cn,far]

theorem actual_density {N c L R : ℕ} {F : Finset (Finset ℤ)} {P T : Finset ℤ}
    (lo : 5600 ≤ N) (hi : N < 2^13) (g : RootModel291012.Start N c L R F P T)
    {e : ℝ} (eq : e=(RootModel291012.Omitted N c F).card) (gates : GridProfile.Gates N c L R e) (left : (L:ℝ) ≤ 240*N/1000) (less : e≤(69/20)*N)
    (unit : ∀ S ∈ F, IsAP S → (c:ℤ)∉S → Step S=1) :
    ∀ S ∈ F, (c : ℤ) ∉ S → 61*N < 100*S.card ∧ ((L:ℝ) ≤ 194*N/1000 → 6*e ≤5*N → 663*N < 1000*S.card) := by
  have u := RootAvoidingSteps20258.actual_unit_progressions g unit
  have q : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L : ℝ)-c)*((N : ℝ)-R+1) := by
    have r : ((Avoiders (F.filter IsAP) (c : ℤ)).card : ℝ) ≤ ((L-c)*(N-R+1) : ℕ) := by
      exact_mod_cast u
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub g.root_left.le,
      Nat.cast_sub g.right_ground] using r
  have nlo : (5600:ℝ)≤N := by exact_mod_cast lo
  have cl : (c:ℝ)≤L := by exact_mod_cast g.root_left.le
  have rn : (R:ℝ)≤N := by exact_mod_cast g.right_ground
  -- The same square that projects the width also pays for the intervals.
  have charge : (129/200)*((L:ℝ)-c)*((N:ℝ)-R) ≤ (21/2)*N+e+6200 := by
    unfold GridProfile.Gates RootModel291012.Width ShortSupplyProfile20258.alpha ShortSupplyProfile20258.kappa at gates
    nlinarith only [gates,sq_nonneg ((N:ℝ)-R-129/200*L),sq_nonneg ((L:ℝ)-250),
      Nat.cast_nonneg (α:=ℝ) c, Nat.cast_nonneg (α:=ℝ) L,rn]
  intro S hs miss
  have proper : S ⊂ Ground N := Finset.ssubset_iff_subset_ne.mpr
    ⟨g.legal.1 S hs,fun he => miss (he ▸ g.root_mem)⟩
  have smaller : S.card<N := by simpa only [ground_card] using Finset.card_lt_card proper
  have quad := MixedOmitter20258.actual_quadratic (by omega : 2 ≤ N) g.legal hs miss (by omega)
  unfold ShortTransversal20258.rootPrice at quad
  have obs := (GridObstruction.actual lo hi g.root_mem g.legal g.near_card g.root).2.2
  have nn := mul_le_mul_of_nonneg_right nlo (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · by_contra! h
    have sm : 100*(S.card:ℝ)≤61*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=61*(N:ℝ)/100) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    nlinarith only [obs,eq,q,quad,pay,charge,left,cl,less,nlo,nn,Nat.cast_nonneg (α:=ℝ) c]
  · intro later tight
    by_contra! h
    have sm : 1000*(S.card:ℝ)≤663*N := by exact_mod_cast h
    have pay := price_mono (s:=(S.card:ℝ)) (u:=663*(N:ℝ)/1000) (n:=(N:ℝ))
      (by linarith only [sm]) (by linarith only [sm,nlo])
    nlinarith only [obs,eq,q,quad,pay,charge,later,cl,tight,nlo,nn,Nat.cast_nonneg (α:=ℝ) c]

#print axioms actual_density
end
end JSP233.GridDensity
