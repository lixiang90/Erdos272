module

public import Erdos272.Graded.N339.GradeRebates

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

def singles (a w f ν : ℕ) :=
  let raw := f*(w/2)
  min raw (max (GradeMidpoint.solos a w f) (raw-ν))

private theorem outside (ρ : Rates) (ap : APAt d p P) (inc : P⊆line S d p) (big : E≤P.card)
    (few : (others S d p).card≤3) :
    S.card.choose 3+(Pool (line S d p)).card≤(Pool S).card+(line S d p).card.choose 3+
      singles P.card (line S d p).card (others S d p).card ρ.middle+
      extra (others S d p).card+(if GradeMidpoint.rare E S then ρ.middle else 0) := by
  have raw := GradeOrbit.recover few
  unfold singles
  dsimp only
  split
  · omega
  next h =>
    have := GradeMidpoint.recover ap inc big few h
    omega

def exposed (E : ℕ) (ρ : Rates) (a e f : ℕ) :=
  let w := a+e-f
  (a+e).choose 3+inside E ρ a e f-
    (w.choose 3+singles a w f ρ.middle+extra f)

def off (E : ℕ) (ρ : Rates) (a e : ℕ) :=
  min (exposed E ρ a e 1) (min (exposed E ρ a e (min e 2)) (exposed E ρ a e e))

private theorem away (ρ : Rates) (lo : 3≤E) (long : E≤MaxAPSize S) (hi : N≤2^18) (inside : S⊆Ground N)
    (two : 2≤S.card) (top : S.card≤225) (small : Defect S≤3)
    (hp : MaximalAPCore S P) (atP : APAt d p P) (sz : P.card=MaxAPSize S)
    (non : ¬S⊆line S d p) :
    off E ρ (MaxAPSize S) (Defect S)≤(Pool S).card+bonus E ρ S := by
  let W := line S d p
  let f := (others S d p).card
  have sub : W⊆S := Finset.filter_subset _ _
  have core : P⊆W := by
    intro y hy
    obtain ⟨_,_,_,r⟩ := atP
    exact Finset.mem_filter.mpr ⟨hp.1 hy,((r y).mp hy).2.2⟩
  have size : MaxAPSize W=MaxAPSize S := by
    refine le_antisymm (Finset.sup_le ?_) (sz ▸ AP_card_le_max hp.2.1 core)
    intro R hr
    obtain ⟨inc,ap⟩ := Finset.mem_filter.mp hr
    exact AP_card_le_max ap ((Finset.mem_powerset.mp inc).trans sub)
  have len := maxAPSize_le_card W
  have count := Finset.card_le_card sub
  have eq : f=S.card-W.card := Finset.card_sdiff_of_subset sub
  have pos : 0<f := by
    by_contra! h
    exact non (Finset.eq_of_subset_of_card_le sub (by omega)).symm.subset
  have fe : f≤Defect S := by unfold Defect;omega
  have big := long.trans_eq sz.symm
  have bound := outside ρ atP core big (fe.trans small)
  have rest : (if f<Defect S then GradeMinor.value (MaxAPSize S) (Defect S-f) else 0)
      ≤(Pool W).card := by
    split
    swap
    · exact Nat.zero_le _
    next h =>
      have bad : ¬IsAP W := by
        intro ok
        have := AP_card_le_max ok sub
        unfold Defect at h
        omega
      have large := two_le_maxAPSize two
      exact GradeMinor.intrinsic hi (sub.trans inside) bad (by omega) (count.trans top)
        size.ge (by unfold Defect;omega)
  rw [←sz] at rest
  have ins := inner ρ hp atP core big
    (show Defect S-(others S d p).card=W.card-P.card from by
      change Defect S-f=W.card-P.card
      unfold Defect
      omega) rest
  rw [sz] at ins bound
  refine le_trans (b:=exposed E ρ (MaxAPSize S) (Defect S) f) ?_ ?_
  · unfold off
    by_cases one : f=1
    · rw [one];exact min_le_left ..
    apply le_trans (min_le_right ..)
    by_cases two : f=2
    · rw [show min (Defect S) 2=f by omega];exact min_le_left ..
    rw [show f=Defect S by omega];exact min_le_right ..
  have all : MaxAPSize S+Defect S=S.card := by unfold Defect;omega
  have card : S.card-f=W.card := by omega
  unfold exposed
  rw [all,card]
  unfold bonus
  rw [max_eq_right lo]
  dsimp only [W,f] at ins bound card ⊢
  omega

/-- An exact small defect can be priced using either the exterior
count or a missing neighborhood of the core. -/
def credit (E : ℕ) (ρ : Rates) (a b e : ℕ) :=
  let old := GradeMinor.value a e
  if 3≤E ∧ a=b ∧ E≤a ∧ a≤20 ∧ e≤3 then
    max old (min (off E ρ a e) (min (old+ρ.aligned) (GradeDistant.price a e E)))
  else old

theorem credit_bound (E : ℕ) (ρ : Rates) (hi : N≤2^18) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (two : 2≤S.card) (top : S.card≤225)
    (lo : a'≤MaxAPSize S) (high : MaxAPSize S≤b') (few : e≤Defect S)
    (stable : Defect S=e ∨ 17<e) :
    credit E ρ a' b' e≤(Pool S).card+bonus E ρ S := by
  have old := GradeMinor.intrinsic hi inside bad two top lo few
  unfold credit
  dsimp only
  split
  swap
  · exact old.trans (Nat.le_add_right ..)
  next ok =>
    have eq : a'=MaxAPSize S := by omega
    have size : e=Defect S := by omega
    subst a' e
    refine max_le (old.trans (Nat.le_add_right ..)) ?_
    obtain ⟨P,d,p,_,sub,sz,hp,atP,_⟩ := actual_source_core two
    by_cases aligned : S⊆line S d p
    swap
    · exact (min_le_left ..).trans (away ρ (by omega) (by omega) hi inside two top
        (by omega) hp atP sz aligned)
    apply le_trans (min_le_right ..)
    by_cases hit : Close E S P d
    · unfold bonus
      rw [ite_eq_left (mark hp atP aligned (by omega) hit)]
      exact (min_le_left ..).trans (Nat.add_le_add old (by omega))
    have large := GradeDistant.charge hp atP aligned hit
    rw [Finset.card_sdiff_of_subset sub,sz] at large
    exact (min_le_right ..).trans (large.trans (Nat.le_add_right ..))

end
end JSP233.GradeGaps
