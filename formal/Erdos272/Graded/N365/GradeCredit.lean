module

public import Erdos272.Graded.N365.GradeSideCount

@[expose] public section
namespace JSP233.GradeOrbit
open StarCompletion APGeometry IntrinsicTriples208 ActualAPCount208 TripleCodes208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d p x y z a b c : ℤ} {S Q B : Finset ℤ}

open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000
variable {P : Finset ℤ} {E : ℕ}

variable {N a' b' e ρ : ℕ}

def exposed (a e f : ℕ) :=
  let w := a+e-f
  (a+e).choose 3+(if f<e then GradeMinor.value a (e-f) else 0)-
    (w.choose 3+f*(w/2)+extra f)

def off (a e : ℕ) :=
  min (exposed a e 1) (min (exposed a e (min e 2)) (exposed a e e))

private theorem away (hi : N≤2^18) (inside : S⊆Ground N)
    (two : 2≤S.card) (top : S.card≤225) (small : Defect S≤3)
    (hp : MaximalAPCore S P) (atP : APAt d p P) (sz : P.card=MaxAPSize S)
    (non : ¬S⊆line S d p) : off (MaxAPSize S) (Defect S)≤(Pool S).card := by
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
  have bound := recover (show (others S d p).card≤3 from fe.trans small)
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
  refine le_trans (b:=exposed (MaxAPSize S) (Defect S) f) ?_ ?_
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
  change S.card.choose 3+(Pool W).card≤(Pool S).card+W.card.choose 3+f*(W.card/2)+extra f at bound
  dsimp only
  omega

/-- An exact small defect can be priced using either the exterior
count or a missing neighborhood of the core. -/
def credit (E ρ a b e : ℕ) :=
  let old := GradeMinor.value a e
  if a=b ∧ E≤a ∧ a≤20 ∧ e≤3 then
    max old (min (off a e) (min (old+ρ) (e*remote a E)))
  else old

theorem credit_bound (E ρ : ℕ) (hi : N≤2^18) (inside : S⊆Ground N)
    (bad : ¬IsAP S) (two : 2≤S.card) (top : S.card≤225)
    (lo : a'≤MaxAPSize S) (high : MaxAPSize S≤b') (few : e≤Defect S)
    (stable : Defect S=e ∨ 17<e) :
    credit E ρ a' b' e≤(Pool S).card+(if marked E S then ρ else 0) := by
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
    · exact (min_le_left ..).trans ((away hi inside two top (by omega) hp atP sz aligned).trans
        (Nat.le_add_right ..))
    apply le_trans (min_le_right ..)
    by_cases hit : Close E S P d
    · rw [ite_eq_left (mark hp atP aligned (by omega) hit)]
      exact (min_le_left ..).trans (Nat.add_le_add_right old _)
    have large := remote_bound hp atP aligned hit
    rw [Finset.card_sdiff_of_subset sub,sz] at large
    exact (min_le_right ..).trans (large.trans (Nat.le_add_right ..))

end
end JSP233.GradeOrbit
