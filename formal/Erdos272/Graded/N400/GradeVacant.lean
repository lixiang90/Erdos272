module

public import Erdos272.Graded.N400.GradeBlank
public import Erdos272.Graded.N400.GradePayment

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion APClasses88404 GradeMass SourceBridge208 ShortCost
open FirstSparseCut20258 PrivatePairExistence Density41
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {N m d : ℕ} {F : Finset (Finset ℤ)} {c : ℤ} {T : Finset ℤ}

def allowance (n : ℕ) := if n≤469 then n+45 else n+93

private theorem pair {x y : ℤ} (hi : N≤720) (law : Legal (Ground N) F)
    (lt : x<y) (left : ∀ S∈F,x∈S) (right : ∀ S∈F,y∈S) :
    mass F≤allowance N := by
  unfold allowance
  split
  · rename_i small
    have h := GradeFlow.pair_mass law lt left right small (Finset.empty_subset _) (fun _ _ => by simp)
    have b (g : ℕ) : SpikeWeight.extra g GradeFlow.spikes≤12 := by
      simp only [SpikeWeight.extra,GradeFlow.spikes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      split_ifs <;> omega
    unfold mass
    have := b (y-x).toNat
    omega
  have h := ShortTrace.pair_mass (by decide : 720≤949) peaks uniform law lt left right hi
    (Finset.empty_subset _) (fun _ _ => by simp)
  have b (g : ℕ) : SpikeWeight.extra g peaks≤36 := by
    simp only [SpikeWeight.extra,peaks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split_ifs <;> omega
  unfold mass
  have := b (y-x).toNat
  omega

def hitFee (n m : ℕ) := if n≤469 then m*(n+20)+121 else m*(n+41)+318

/-- One point of the common segment costs at most m point pairs.
Outside it, count each witness pair only once. -/
theorem chargeExact {K : Finset ℤ} {M : Finset (ℤ × ℤ)}
    (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T)
    (sub : K⊆Ground N)
    (holes : ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈M,p.1∈S ∧ p.2∈S ∧ p.1<p.2) :
    mass F+K.card.choose 2*m≤K.card*hitFee N m+M.card*allowance N := by
  let hit := fun S : Finset ℤ => (S∩K).Nonempty
  let R := F.filter fun S => ¬hit S
  have mid : mass (F.filter hit)+K.card.choose 2*m≤K.card*hitFee N m := by
    have next (x) (hx : x∈K) : ∃ V⊆Ground N,x∉V ∧ V.card≤m ∧
        ∀ S∈F.filter hit,(S∩V).Nonempty := by
        obtain ⟨V,hv,skip,small⟩ := cut.crooked x (sub hx)
        have mem := (Finset.mem_filter.mp hv).1
        refine ⟨V,law.1 V mem,skip,small,?_⟩
        intro S hs
        obtain ⟨i,t⟩ := Finset.mem_filter.mp hs
        have ne : S.Nonempty := t.mono Finset.inter_subset_left
        have vt := meets_of_mem law i ne V mem
        rwa [Finset.inter_comm]
    have all : ∀ S∈F.filter hit,(S∩K).Nonempty := fun _ h => (Finset.mem_filter.mp h).2
    unfold hitFee
    split
    · rename_i h
      exact GradeFlow.double law (Finset.filter_subset hit F) h sub all next
    exact PrefixMass.double law (Finset.filter_subset hit F) hi sub all next
  let marker := fun p : ℤ × ℤ => fun S : Finset ℤ => p.1∈S ∧ p.2∈S ∧ p.1<p.2
  have cap (p) (_ : p∈M) : mass (R.filter (marker p))≤allowance N := by
    rcases (R.filter (marker p)).eq_empty_or_nonempty with e|⟨S,hs⟩
    · simp [e,mass]
    have inc : R.filter (marker p)⊆F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have h (U) (hu : U∈R.filter (marker p)) := (Finset.mem_filter.mp hu).2
    exact pair hi ⟨fun U hu => law.1 U (inc hu),fun U hu V hv => law.2 U (inc hu) V (inc hv)⟩
      (h S hs).2.2 (fun U hu => (h U hu).1) (fun U hu => (h U hu).2.1)
  have rest : mass R≤M.card*(allowance N) := by
    have up := Finset.sum_le_sum cap
    rw [Finset.sum_const,smul_eq_mul] at up
    refine le_trans ?_ up
    unfold mass
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S hs => ?_
    obtain ⟨i,h⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,hp,ok⟩ := holes _ i h
    exact le_trans (le_of_eq (ite_eq_left (show marker p S from ok)).symm)
      (Finset.single_le_sum (f:=fun t => if marker t S then min 5 (Defect S) else 0)
        (fun _ _ => Nat.zero_le _) hp)
  unfold mass at *
  rw [←Finset.sum_filter_add_sum_filter_not F hit,add_right_comm]
  exact Nat.add_le_add mid rest

theorem charge {K : Finset ℤ} {M : Finset (ℤ × ℤ)}
    (hi : N≤720) (law : Legal (Ground N) F) (cut : Cut N F m c T) (low : 7≤m)
    (sub : K⊆Ground N)
    (holes : ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈M,p.1∈S ∧ p.2∈S ∧ p.1<p.2) :
    mass F≤(K.card*m+M.card)*(allowance N) := by
  have cap : hitFee N m≤m*allowance N := by
    unfold hitFee allowance
    split <;> simp only [Nat.mul_add] <;> omega
  rw [Nat.add_mul,Nat.mul_assoc]
  exact ((Nat.le_add_right ..).trans (chargeExact hi law cut sub holes)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _)

end JSP233.GradeBlank
