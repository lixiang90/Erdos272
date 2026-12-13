module

public import Erdos272.Counting.N9000.EndpointGap
public import Erdos272.Arithmetic.N1600.SpikeSigma

@[expose] public section
namespace JSP233.SpikeHigh
open StarCompletion APGeometry APCount41 APPrepare49 HarmonicAbel29
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- The upper endpoint and the root belong to the same progression.
Thus its step divides the positive gap, even before any estimates on lengths. -/
theorem high {N c L : ℕ} {G : Finset (Finset ℤ)} (law : Legal (Ground N) G) (lt : c<L) (lim : L≤1120)
    (hit : ∀ S∈HighCut G (c:ℤ) (L:ℤ), (c:ℤ)∈S) :
    ((HighCut G (c:ℤ) (L:ℤ)).card:ℝ) ≤ (L:ℝ)*(24/7) ∧
    ((HighCut G (c:ℤ) (L:ℤ)).card:ℝ) ≤ (L:ℝ)*(3/2+((L:ℝ)-c)/12) := by
  let A := HighCut G (c:ℤ) (L:ℤ)
  have data (S : Finset ℤ) (hs : S∈A) : S∈G ∧ IsAP S ∧ 4≤S.card :=
    actual_large_AP_member (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have last (S) (hs : S∈A) : High S=L := (Finset.mem_filter.mp hs).2
  have maps : Set.MapsTo Step A ((L-c).divisors) := by
    intro S hs
    have ap := (data S hs).2.1
    obtain ⟨pos,_,p⟩ := actual_step ap
    have dv := apAt_dvd_sub p (hit S hs) (high_spec (isAP_nonempty ap)).1
    rw [last S hs,←Nat.cast_sub lt.le] at dv
    exact Nat.mem_divisors.mpr ⟨by exact_mod_cast dv,by omega⟩
  have one (d : ℕ) (mem : d∈(L-c).divisors) :
      ((A.filter fun S => Step S=d).card:ℝ) ≤ (L:ℝ)*(1/(d:ℝ)) := by
    let U := A.filter fun S => Step S=d
    have pos : 0<d := Nat.pos_of_mem_divisors mem
    have ends (S) (hs : S∈U) : High S=L ∧ High S=Low S+((S.card-1:ℕ):ℤ)*d := by
      obtain ⟨ha,e⟩ := Finset.mem_filter.mp hs
      obtain ⟨m,ap,four⟩ := data S ha
      exact ⟨last S ha,by simpa only [e] using
        (ShortAP208.actual_root_position (law.1 S m) ap (by omega) (hit S ha)).2.2.2⟩
    have bound : U.card ≤ L/d := by
      let f := fun S : Finset ℤ => S.card-1
      have into : Set.MapsTo f U (Finset.Icc 1 (L/d)) := by
        intro S hs
        have ha := (Finset.mem_filter.mp hs).1
        obtain ⟨m,ap,four⟩ := data S ha
        have low := (mem_ground N _).mp (law.1 S m (low_spec (isAP_nonempty ap)).1)
        have h := ends S hs
        refine Finset.mem_Icc.mpr ⟨by dsimp [f]; omega,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
        exact_mod_cast (show ((S.card-1:ℕ):ℤ)*d≤L by omega)
      have inj : Set.InjOn f (↑U : Set (Finset ℤ)) := by
        intro S hs T ht eq
        have stride (V) (hv : V∈U) : V.Nonempty ∧ ∃ p, APAt d p V := by
          obtain ⟨ha,e⟩ := Finset.mem_filter.mp hv
          have ap := (data V ha).2.1
          obtain ⟨_,p,atp⟩ := actual_step ap
          exact ⟨isAP_nonempty ap,p,by simpa only [e] using atp⟩
        obtain ⟨sn,_,sp⟩ := stride S hs
        obtain ⟨tn,_,tp⟩ := stride T ht
        have h := ends S hs
        have k := ends T ht
        change S.card-1=T.card-1 at eq
        rw [eq] at h
        exact same_step_equal_of_endpoints sn tn sp tp (by omega) (by omega)
      simpa using Finset.card_le_card_of_injOn f into inj
    rw [←mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le pos).mp bound
  have cost := Finset.sum_le_sum one
  rw [←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise maps,←Finset.mul_sum] at cost
  have lin := SpikeSigma.linear (g:=L-c) (by omega) (by omega)
  rw [Nat.cast_sub lt.le] at lin
  exact ⟨cost.trans (mul_le_mul_of_nonneg_left (SpikeSigma.uniform (by omega) (by omega)) (Nat.cast_nonneg _)),
    cost.trans (mul_le_mul_of_nonneg_left lin (Nat.cast_nonneg _))⟩

#print axioms high
end
end JSP233.SpikeHigh
