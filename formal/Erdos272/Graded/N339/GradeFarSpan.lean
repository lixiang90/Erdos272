module

public import Erdos272.Graded.N339.GradeMidRecover
import all Erdos272.Graded.N365.GradeRemote

@[expose] public section
namespace JSP233.GradeDistant
open StarCompletion APGeometry APCount41 IntrinsicTriples208 ActualAPCount208 TripleCodes208
open SourceBridge208 NearAP36 ActualRun200000 CoreNormal200000 PairPool200000
open ActualCorePairs200000 CorePairHull200000 RunTrace200000 GradeOrbit
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d p x y z a b c g w : ℤ} {S P Q R : Finset ℤ} {E : ℕ}

private theorem multiple (atR : APAt g w R) (sub : R⊆S) (aligned : S⊆line S d p)
    (l : a∈R) (r : b∈R) (lt : a<b) : d∣g := by
  have hi := Int.le_of_dvd (by omega : 0<b-a) (apAt_dvd_sub atR l r)
  have z : a+g∈R := apAt_fill atR l r (by have := atR.1; omega) (by omega) (by simp)
  simpa using dvd_sub (Finset.mem_filter.mp (aligned (sub z))).2
    (Finset.mem_filter.mp (aligned (sub l))).2

/-- A progression crossing the gap has few core sites. Every other
position consumes a distinct exterior site. -/
theorem span (ap : APAt d p P) (aligned : S⊆line S d p) (far : ¬Close E S P d)
    (atR : APAt g w R) (sub : R⊆S) (l : x∈S\P) (xs : x∈R) (zr : z∈R) (zp : z∈P) :
    R.card≤(S\P).card+(P.card-1)/(E+1)+1 := by
  obtain ⟨hS,hP⟩ := Finset.mem_sdiff.mp l
  have neq : x≠z := fun e => hP (e ▸ zp)
  have dvd : d∣g := by
    rcases lt_or_gt_of_ne neq with lt|lt
    · exact multiple atR sub aligned xs zr lt
    exact multiple atR sub aligned zr xs lt
  obtain ⟨q,rfl⟩ := dvd
  have qpos := pos_of_mul_pos_right atR.1 ap.1.le
  let k := q.toNat
  have kp : 0<k := by omega
  have eq : (k:ℤ)=q := Int.toNat_of_nonneg qpos.le
  have part : R⊆Run S (d*k) x := by
    rw [eq];exact covers_subset_run sub (apAt_rebase atR xs) xs
  have high : E+1≤k := by
    by_contra! low
    exact far (GradeOrbit.enter ap.1 l kp (by omega) ⟨z,Finset.mem_inter.mpr ⟨zp,part zr⟩⟩)
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (aligned hS)).2
  let n : Normalization d (x-p) := ⟨d,1,i,ap.1,by decide,by simp,by rw [hi,mul_comm],by simp⟩
  have cp : IsCoprime (k:ℤ) (n.h:ℤ) := ⟨0,1,by simp [n]⟩
  have lim : (P∩R).card≤GapCore.slots P.card k :=
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl P) part)).trans
      (GapCore.line_size n hS ap kp cp).1
  have pos := Finset.card_pos.mpr (show P.Nonempty from ⟨z,zp⟩)
  have small : (P∩R).card≤(P.card-1)/(E+1)+1 := by
    unfold GapCore.slots at lim
    rw [show P.card+k-1=P.card-1+k by omega,Nat.add_div_right _ kp] at lim
    exact lim.trans (Nat.add_le_add_right (Nat.div_le_div_left high (by omega)) _)
  have sep : (R\P).card≤(S\P).card := Finset.card_le_card (Finset.sdiff_subset_sdiff sub (Finset.Subset.refl P))
  have num := Finset.card_sdiff_add_card_inter R P
  rw [Finset.inter_comm] at num
  omega

theorem indices (atR : APAt g w R) (ha : a∈R) (hb : b∈R) (hc : c∈R)
    (ab : a<b) (bc : b<c) :
    ∃ i j : ℤ,0 < i ∧ i<j ∧ j<R.card ∧ b-a=i*g ∧ c-a=j*g := by
  obtain ⟨i,e⟩ := apAt_dvd_sub atR ha hb
  obtain ⟨j,h⟩ := apAt_dvd_sub atR ha hc
  have i0 := pos_of_mul_pos_right (show 0<g*i by omega) atR.1.le
  have ij := lt_of_mul_lt_mul_left (show g*i<g*j by omega) atR.1.le
  refine ⟨i,j,i0,ij,?_,by rw [mul_comm];exact e,by rw [mul_comm];exact h⟩
  let L := Finset.Icc (0:ℤ) j
  have lim : L.card≤R.card := by
    refine Finset.card_le_card_of_injOn (fun k : ℤ => a+g*k) ?_ ?_
    · intro k hk
      obtain ⟨l,u⟩ := Finset.mem_Icc.mp hk
      have := mul_le_mul_of_nonneg_left u atR.1.le
      have := mul_nonneg atR.1.le l
      change a+g*k∈R
      exact apAt_fill atR ha hc (by omega) (by omega) (by simp)
    intro l _ k _ h
    exact mul_left_cancel₀ atR.1.ne' (add_left_cancel h)
  unfold L at lim
  rw [Int.card_Icc] at lim
  omega

end
end JSP233.GradeDistant
