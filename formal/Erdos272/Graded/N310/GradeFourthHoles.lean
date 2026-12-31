module

public import Erdos272.Graded.N339.GradeCornerCost
import all Erdos272.Graded.N339.GradeCornerCost
public import Erdos272.Graded.N310.GradeFourthDual

@[expose] public section
namespace JSP233.GradeFour
open GradeCorner (Covered Clamped Inside grid gap middle indices locate between)
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}
open FirstSparseCut20258 PrivatePairExistence Density41 SourceBridge208
variable {g m : ℕ} {J : Finset (ℤ × ℤ)} {c : ℤ}

variable {p : ℤ × ℤ}

def hitPrice (n m : ℕ) := m*(n+7)+116

def cell (n r g : ℕ) := if r=0 then n+28 else 2*r+28+((n-2*r-1)/g+1)

/-- Delete the inaccessible part of the central interval before
charging a fixed pair. -/
theorem pair (hi : n≤317) (size : 2*r<n)
    (law : Legal (Ground n) F) (cov : r=0 ∨ Covered n r F)
    (pos : 0<d) (b : Inside n r d c p)
    (sub : A⊆F) (cl : ∀ S∈A,Clamped d p S) :
    four A≤cell n r (gap d c p) := by
  have legal : Legal (Ground n) A := ⟨fun S h => law.1 S (sub h),
    fun S h T g => law.2 S (sub h) T (sub g)⟩
  have fee : SpikeWeight.extra (p.2-p.1).toNat GradeFourth.spikes≤10 := by
    simp [GradeFourth.spikes,SpikeWeight.extra]
    split_ifs <;> omega
  by_cases zero : r=0
  · have h := GradeFourth.pair_mass legal (b.2.2.1.trans b.2.2.2.1)
      (fun S hs => (cl S hs).1) (fun S hs => (cl S hs).2.1) hi (D:=∅)
      (Finset.empty_subset _) (fun _ _ => by simp)
    rw [Finset.card_empty] at h
    unfold four cell
    rw [ite_eq_left zero]
    omega
  have covered := cov.resolve_left zero
  let W := middle n r
  let D := W.filter fun z => (gap d c p:ℤ)∣z-p.1
  have order := b.2.2.1.trans b.2.2.2.1
  have small : W⊆Ground n := by
    intro z hz
    have := Finset.mem_Icc.mp hz
    exact (mem_ground n z).mpr (by omega)
  have lim : D.card≤(n-2*r-1)/gap d c p+1 := by
    have y := between (a:=r+1) (b:=n-r) (d:=gap d c p) (T:=D)
      (t:=p.1) (by have := (mem_ground n _).mp (small b.1);omega) (by
        intro z hz
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
        omega) (fun z hz => (Finset.mem_filter.mp hz).2)
    rwa [show n-r-(r+1)=n-2*r-1 by omega] at y
  have bad (S) (hs : S∈A) : Disjoint S (W\D) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨i,j⟩ := Finset.mem_sdiff.mp h
    exact j (Finset.mem_filter.mpr ⟨i,grid law covered pos b (sub hs) (cl S hs) z hz i⟩)
  have h := GradeFourth.pair_mass legal order (fun S hs => (cl S hs).1)
    (fun S hs => (cl S hs).2.1) (by omega) (Finset.sdiff_subset.trans small) bad
  have whole : W.card=n-2*r := by unfold W middle;rw [Int.card_Icc];omega
  have eq := Finset.card_sdiff_add_card_eq_card (show D⊆W from Finset.filter_subset ..)
  unfold cell four
  rw [ite_eq_right zero]
  omega

def surcharge (n r g : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => surcharge n r g i+(i-1)*(cell n r i-cell n r g)

/-- For a fixed gap j there are at most j-1 pairs straddling c.
Use the price at g for the long gaps and pay separately for the others. -/
theorem aggregate (pos : 0<d) (hist : ∀ p∈J,Inside n r d c p) (hg : 0<g) :
    (∑ p∈J,cell n r (gap d c p))≤J.card*cell n r g+surcharge n r g g := by
  let f := fun p => cell n r (gap d c p)-cell n r g
  have total (i : ℕ) : ∑ p∈J.filter (fun p => gap d c p < i),f p≤surcharge n r g i := by
    induction i with
    | zero => simp [surcharge]
    | succ i ih =>
      have eq : J.filter (fun p => gap d c p < i+1)=
          (J.filter fun p => gap d c p < i)∪(J.filter fun p => gap d c p=i) := by
        ext p
        simp only [Finset.mem_union,Finset.mem_filter]
        by_cases hp : p∈J <;> simp [hp]
        omega
      have ds : Disjoint (J.filter fun p => gap d c p < i) (J.filter fun p => gap d c p=i) := by
        refine Finset.disjoint_left.mpr fun p a b => ?_
        exact (Finset.mem_filter.mp a).2.ne (Finset.mem_filter.mp b).2
      rw [eq,Finset.sum_union ds,surcharge]
      apply Nat.add_le_add ih
      refine le_trans (Finset.sum_le_sum (g:=fun _ => cell n r i-cell n r g) ?_) ?_
      · intro p hp
        unfold f
        rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (GradeCorner.count pos hist i)
  have le (p) (_hp : p∈J) :
      cell n r (gap d c p)≤cell n r g+if gap d c p<g then f p else 0 := by
    unfold f
    split
    · omega
    rename_i ge
    have : (n-2*r-1)/gap d c p≤(n-2*r-1)/g := Nat.div_le_div_left (le_of_not_gt ge) hg
    unfold cell
    split <;> omega
  have up := Finset.sum_le_sum le
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter] at up
  exact up.trans (Nat.add_le_add_left (total g) _)

theorem charge {K : Finset ℤ} {x : ℤ} {T : Finset ℤ}
    (hi : n≤317) (size : 2*r<n)
    (law : Legal (Ground n) F) (cut : Cut n F m x T) (cov : r=0 ∨ Covered n r F)
    (pos : 0<d) (sub : K⊆Ground n) (ok : ∀ p∈J,Inside n r d c p)
    (holes : ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈J,Clamped d p S) (hg : 0<g) :
    four F+K.card.choose 2*m≤K.card*hitPrice n m+J.card*cell n r g+surcharge n r g g := by
  let hit := fun S : Finset ℤ => (S∩K).Nonempty
  let R := F.filter fun S => ¬hit S
  have mid : four (F.filter hit)+K.card.choose 2*m≤K.card*hitPrice n m := by
    have next (x) (hx : x∈K) : ∃ V⊆Ground n,x∉V ∧ V.card≤m ∧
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
    unfold hitPrice
    exact GradeFourth.double law (Finset.filter_subset hit F) (by omega) sub all next
  let marker := Clamped d
  have cap (p) (hp : p∈J) : four (R.filter (marker p))≤cell n r (gap d c p) :=
    pair hi size law cov pos (ok p hp) ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _)) (fun _ h => (Finset.mem_filter.mp h).2)
  have rest : four R≤J.card*cell n r g+surcharge n r g g := by
    have up := (Finset.sum_le_sum cap).trans (aggregate pos ok hg)
    refine le_trans ?_ up
    unfold four
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S hs => ?_
    obtain ⟨i,h⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,hp,ok⟩ := holes _ i h
    exact le_trans (le_of_eq (ite_eq_left (show marker p S from ok)).symm)
      (Finset.single_le_sum (f:=fun t => if marker t S then min 4 (Defect S) else 0)
        (fun _ _ => Nat.zero_le _) hp)
  unfold four at *
  rw [←Finset.sum_filter_add_sum_filter_not F hit,add_right_comm]
  rw [Nat.add_assoc (K.card*hitPrice n m)]
  exact Nat.add_le_add mid rest

end JSP233.GradeFour
