module

public import Erdos272.Core.N712.GapCoreFloor
import all Erdos272.Graded.N400.GradeSpacing
import all Erdos272.Core.N736.TwoMarksFactors
import all Erdos272.Core.N736.TwoMarksTriples

@[expose] public section
namespace JSP233.GradeMinor
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CorePairHull200000 IndexedCorePairs200000
open TwoMarksSieve PrimePairResidue200000
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {x y d p : ℤ} {S P : Finset ℤ} {a s g : ℕ} {r : ℤ} {U T : ℕ → Prop}

/-- Target for a pair of exterior points. -/
def pairs (a : ℕ) := if a<10 then 2 else if a<12 then 3 else 4

private theorem separated {B : Finset ℕ} {l u v : ℕ} (low : l≤u)
    (inside : ∀ i∈B,l≤ i ∧ i<u) (jump : ∀ i∈B,∀ j∈B,i<j → v≤j-i) :
    B.card*v≤u-l+v-1 := by
  by_cases zero : v=0
  · simp [zero]
  have h := GradeContact.packed (I:=B) (fun i => (i:ℤ)) (L:=(l:ℤ)-v)
    (U:=(u:ℤ)-1) (r:=(v:ℤ))
    (fun i hi j hj ne le => by have := jump i hi j hj (by omega); omega)
    (by omega) (fun i hi => by have := inside i hi; omega)
  have p : (B.card:ℤ)*v≤(↑(u-l+v-1):ℤ) := by omega
  exact_mod_cast p

/-- Off one exceptional interval the unprotected indices are in one
residue class. Bound them on the two complementary intervals. -/
private theorem outside {l u v : ℕ} (low : l≤u) (high : u≤a)
    (jump : ∀ i j, i<j → j<a → ¬T i → ¬T j → ¬U i → ¬U j → v≤j-i)
    (band : ∀ i, i<a → T i → l≤ i ∧ i<u) :
    (a-((Finset.range a).filter U).card)*v≤(u-l)*v+(a-(u-l))+2*(v-1) := by
  let B := Finset.range a
  let X := B.filter fun i => ¬U i
  let L := X.filter fun i => i<l
  let R := X.filter fun i => u≤ i
  have left (i) (m : i∈L) : i<l ∧ ¬U i ∧ ¬T i := by
    obtain ⟨h,s⟩ := Finset.mem_filter.mp m
    exact ⟨s,(Finset.mem_filter.mp h).2,fun y => s.not_ge (band i (by omega) y).1⟩
  have right (i) (m : i∈R) : u≤ i ∧ i<a ∧ ¬U i ∧ ¬T i := by
    obtain ⟨h,s⟩ := Finset.mem_filter.mp m
    have p := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    exact ⟨s,p,(Finset.mem_filter.mp h).2,fun y => s.not_gt (band i p y).2⟩
  have h1 := separated (B:=L) (v:=v) (Nat.zero_le l) (fun i h => ⟨by omega,(left i h).1⟩)
    (fun i h j g lt => jump i j lt ((left j g).1.trans_le (low.trans high))
      (left i h).2.2 (left j g).2.2 (left i h).2.1 (left j g).2.1)
  have h2 := separated (B:=R) (v:=v) high (fun i h => ⟨(right i h).1,(right i h).2.1⟩)
    (fun i h j g lt => jump i j lt (right j g).2.1
      (right i h).2.2.2 (right j g).2.2.2 (right i h).2.2.1 (right j g).2.2.1)
  have sub : X⊆L∪R∪Finset.Ico l u := by
    intro i h
    simp only [Finset.mem_union,L,R,Finset.mem_filter,h,true_and,Finset.mem_Ico]
    omega
  have size := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_right (Finset.card_union_le ..) _))
  rw [Nat.card_Ico] at size
  have nums := Finset.card_filter_add_card_filter_not (s:=B) U
  change (B.filter U).card+X.card=B.card at nums
  rw [show B.card=a from Finset.card_range a] at nums
  have le := Nat.mul_le_mul_right v size
  rw [Nat.add_mul,Nat.add_mul] at le
  change (a-(B.filter U).card)*v≤_
  rw [show a-(B.filter U).card=X.card by omega]
  omega

private theorem one_residue (lo : 9≤a)
    (dist : ∀ i j,T i → T j → i≤j → j-i≤ if s=2 then 4 else 2)
    (special : s=2 → a=10 → ∀ i j, T i → T j → j-i=4 →
      3≤((Finset.range a).filter U).card)
    (jump : ∀ i j, i<j → j<a → ¬T i → ¬T j → ¬U i → ¬U j →
      (if s=2 then 3 else 2)≤j-i) :
    pairs a≤((Finset.range a).filter U).card := by
  let X := (Finset.range a).filter T
  rcases X.eq_empty_or_nonempty with h|h
  · have p := outside (l:=0) (u:=0) le_rfl (by omega) jump (by
      intro i b t
      have m : i∈X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,t⟩
      simp [h] at m)
    unfold pairs
    split_ifs at * <;> omega
  let l := X.min' h
  let r := X.max' h
  obtain ⟨_,hl⟩ := Finset.mem_filter.mp (X.min'_mem h)
  obtain ⟨b,hr⟩ := Finset.mem_filter.mp (X.max'_mem h)
  have le : l≤r := X.min'_le _ (X.max'_mem h)
  have top : r<a := Finset.mem_range.mp b
  have small := dist l r hl hr le
  have p := outside (l:=l) (u:=r+1) (by omega) top jump (by
    intro i z t
    have m : i∈X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z,t⟩
    exact ⟨X.min'_le _ m,Nat.lt_succ_of_le (X.le_max' _ m)⟩)
  by_cases exc : s=2 ∧ a=10 ∧ r-l=4
  · have := special exc.1 exc.2.1 l r hl hr exc.2.2
    unfold pairs; split_ifs <;> omega
  unfold pairs
  split_ifs at * <;> omega

theorem enough (lo : 9 ≤ a)
    (gap : ∀ i j,T i → T j → i≤j → j-i≤ if s=2 then 4 else 2)
    (special : s=2 → a=10 → ∀ i j, T i → T j → j-i=4 →
      3≤((Finset.range a).filter U).card) (hs : 0<s) (empty : s=1 → ∀ i, ¬T i)
    (miss : Active g s 2 → ∀ q,Active g s q → 3≤q → 3≤s → ∀ i,¬T i)
    (bad : ∀ i, i < a → ¬T i → ¬U i → ∃ p, Active g s p ∧ Hit r s p i)
    (many : ∀ i, i < a → ∀ p q, Active g s p → Active g s q → p≠q → 15 ≤ p*q →
      ¬Hit r s p i → ¬Hit r s q i → U i) : pairs a≤((Finset.range a).filter U).card := by
  by_cases big : ∃ p q, Active g s p ∧ Active g s q ∧ 3 ≤ p ∧ 3 ≤ q ∧ p≠q
  · obtain ⟨p,q,hp,hq,p3,q3,ne⟩ := big
    have price : 15 ≤ p*q := by
      by_cases eq : p=3
      · exact Nat.mul_le_mul p3 (prime5 hq.1 q3 (by omega))
      · exact Nat.mul_le_mul (prime5 hp.1 p3 eq) q3
    have take (j : ℕ) : ∃ i, 3*j≤ i ∧ i≤3*j+2 ∧ ¬Hit r s p i ∧ ¬Hit r s q i :=
      three hp hq p3 q3 _
    choose f h using take
    rw [← Finset.card_range (pairs a)]
    apply Finset.card_le_card_of_injOn f
    · intro j u
      have b := Finset.mem_range.mp u
      have l : f j<a := by have := h j; unfold pairs at b; split_ifs at b <;> omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr l,
        many _ l p q hp hq ne price (h j).2.2.1 (h j).2.2.2⟩
    intro i _ j _ e
    have := h i
    have := h j
    omega
  by_cases double : Active g s 2 ∧ ∃ q, Active g s q ∧ 3 ≤ q
  swap
  · apply one_residue lo gap special
    intro i j lt le v w r t
    obtain ⟨p,hp,x⟩ := bad i (by omega) v r
    obtain ⟨q,hq,y⟩ := bad j le w t
    have p2 := hp.1.two_le
    have q2 := hq.1.two_le
    by_cases ne : p=q
    · subst q
      have := wide hp x y lt
      have off := hp.2.2
      have jump : s=2 → 3≤p := by
        intro eq
        by_contra! low
        exact off (dvd_of_eq (by omega))
      split <;> omega
    by_cases ep : p=2
    · exact False.elim <| double ⟨ep ▸ hp,q,hq,by omega⟩
    by_cases eq : q=2
    · exact False.elim <| double ⟨eq ▸ hq,p,hp,by omega⟩
    exact False.elim <| big ⟨p,q,hp,hq,by omega,by omega,ne⟩
  obtain ⟨two,q,hq,q3⟩ := double
  obtain ⟨u,ul,avoid⟩ := prime_bad_residue two.1 two.2.2 r
  let k := 1-u
  have skip (i : ℕ) : ¬Hit r s 2 (k+2*i) := by
    intro bad
    have := (avoid _).mp bad
    norm_num at this
    unfold k at this
    omega
  have off (i) : ¬T i := by
    by_cases unit : s=1
    · exact empty unit i
    have := two.2.2
    exact miss two q hq q3 (by omega) i
  let X := Finset.range (a/2)
  let Y := X.filter fun i => U (k+2*i)
  let Z := X.filter fun i => ¬U (k+2*i)
  have hit i (m : i∈Z) : Hit r s q (k+2*i) := by
    obtain ⟨b,no⟩ := Finset.mem_filter.mp m
    have := Finset.mem_range.mp b
    obtain ⟨p,hp,h⟩ := bad (k+2*i) (by unfold k;omega) (off _) no
    by_cases t : p=2
    · exact False.elim (skip _ (t ▸ h))
    have := hp.1.two_le
    have e : p=q := Classical.byContradiction fun e => big ⟨p,q,hp,hq,by omega,q3,e⟩
    exact e ▸ h
  have miss := separated (B:=Z) (v:=3) (Nat.zero_le (a/2))
    (fun i m => ⟨Nat.zero_le _,Finset.mem_range.mp (Finset.mem_filter.mp m).1⟩) (by
      intro i m j n ij
      have h := separates hq (hit i m) (hit j n) (by omega)
      rw [show k+2*j-(k+2*i)=2*(j-i) by omega] at h
      exact q3.trans (Nat.le_of_dvd (by omega)
        ((hq.1.dvd_mul.mp h).resolve_left (fun e => q3.not_gt (by
          have := Nat.le_of_dvd (by decide : 0<2) e; omega)))))
  have eq : Y.card+Z.card=a/2 := (Finset.card_filter_add_card_filter_not ..).trans (Finset.card_range _)
  apply le_trans (b:=Y.card) (by unfold pairs; split_ifs <;> omega)
  apply Finset.card_le_card_of_injOn (fun i => k+2*i)
  · intro i m
    obtain ⟨b,p⟩ := Finset.mem_filter.mp m
    have := Finset.mem_range.mp b
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change k+2*i<a; unfold k;omega),p⟩
  intro i _ j _ h
  change k+2*i=k+2*j at h
  omega

end
end JSP233.GradeMinor
