module

public import Erdos272.Graded.N339.GradeVarietySum

@[expose] public section
namespace JSP233.GradeGaps
open GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000
variable {P : Finset ℤ} {E : ℕ}

variable {N a' b' e : ℕ}

structure Rates where
  aligned : ℕ
  mixed : ℕ
  middle : ℕ

def bonus (E : ℕ) (ρ : Rates) (S : Finset ℤ) :=
  (if marked E S then ρ.aligned else 0)+
  (if GradeVariety.mixed (max 3 E) S then ρ.mixed else 0)+
  (if GradeMidpoint.rare (max 3 E) S then ρ.middle else 0)

def fee (n E : ℕ) (ρ : Rates) :=
  GradeOrbit.budget n E*ρ.aligned+
  GradeVariety.budget n (max 3 E)*ρ.mixed+
  GradeMidpoint.budget n (max 3 E)*ρ.middle

theorem total {A : Finset (Finset ℤ)} (law : Legal (Ground N) A) (E : ℕ) (ρ : Rates) :
    (∑ S∈A,bonus E ρ S)≤fee N E ρ := by
  have charge (b c : ℕ) (test : Finset ℤ → Prop)
      (bound : ∀ {F : Finset (Finset ℤ)},Legal (Ground N) F → (∀ S∈F,test S) → F.card≤b) :
      (∑ S∈A,if test S then c else 0)≤b*c := by
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have sub : A.filter test⊆A := Finset.filter_subset _ _
    exact Nat.mul_le_mul_right _ (bound ⟨fun S s => law.1 S (sub s),
      fun S s T t => law.2 S (sub s) T (sub t)⟩ (fun _ s => (Finset.mem_filter.mp s).2))
  unfold bonus fee
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (charge _ _ _ GradeOrbit.population)
    (charge _ _ _ (fun law => GradeVariety.population law (le_max_left 3 E))))
    (charge _ _ _ (fun law => GradeMidpoint.population law (by omega)))

/-- The line and its complement can be charged independently. -/
def inside (E : ℕ) (ρ : Rates) (a e f : ℕ) :=
  let old := if f<e then GradeMinor.value a (e-f) else 0
  if f=1 then max old (min (old+ρ.mixed) (GradeDistant.price a (e-f) E)) else old

theorem inner (ρ : Rates) (hp : MaximalAPCore S P) (atP : APAt d p P)
    (core : P⊆line S d p) (big : E≤P.card)
    (eq : e-(others S d p).card=(line S d p).card-P.card)
    (old : (if (others S d p).card<e then GradeMinor.value P.card
      (e-(others S d p).card) else 0)≤(Pool (line S d p)).card) :
    inside E ρ P.card e (others S d p).card≤(Pool (line S d p)).card+
      (if GradeVariety.mixed E S then ρ.mixed else 0) := by
  unfold inside
  dsimp only
  split
  swap
  · exact old.trans (Nat.le_add_right ..)
  next one =>
    refine max_le (old.trans (Nat.le_add_right ..)) ?_
    let W := line S d p
    have sub : W⊆S := Finset.filter_subset _ _
    have mw : MaximalAPCore W P :=
      ⟨core,hp.2.1,fun U h k => hp.2.2 U h (k.trans sub)⟩
    have grid : W⊆line W d p := fun _ h =>
      Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp h).2⟩
    by_cases near : Close E W P d
    · have hit := GradeVariety.from_line one.le (mark mw atP grid big near)
      rw [ite_eq_left hit]
      exact (min_le_left ..).trans (Nat.add_le_add_right old _)
    have far := GradeDistant.charge mw atP grid near
    rw [Finset.card_sdiff_of_subset core,←eq] at far
    exact (min_le_right ..).trans (far.trans (Nat.le_add_right ..))

end
end JSP233.GradeGaps
