module

public import Erdos272.Counting.N2000.SplitPivot
public import Erdos272.Counting.N1160.TwinMarks

@[expose] public section
namespace JSP233.VisibleWindow
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open APClasses88404 APClassFrame88404 CoverWindow
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {n a k d : ℕ} {F : Finset (Finset ℤ)} {x y z : ℤ}

/-- At a middle site all intervals through at least one of the ends
are still present. Otherwise a left interval misses a right interval. -/
private theorem nested (law : Legal (Ground n) F) (le : x≤y) (ge : y≤z) :
    (zone F x).card≤(zone F y).card ∨ (zone F z).card≤(zone F y).card := by
  have bound (t) (all : ∀ I∈StepAP F 1,t∈I → y∈I) : (zone F t).card≤(zone F y).card := by
    rcases (cover F t).eq_empty_or_nonempty with e|ne
    · rw [zone,e,show insert t (∅ : Finset ℤ)={t} from rfl,Finset.card_singleton]
      exact
        (Finset.card_pos.mpr (show (zone F y).Nonempty from ⟨_,Finset.mem_insert_self ..⟩))
    rw [zone_full ne]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨I,hI,ui⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨i,ti⟩ := Finset.mem_filter.mp hI
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨I,Finset.mem_filter.mpr ⟨i,all I i ti⟩,ui⟩)
  by_cases left : ∀ I∈StepAP F 1,x∈I → y∈I
  · exact .inl (bound x left)
  push Not at left
  obtain ⟨I,i,ix,iy⟩ := left
  refine .inr (bound z ?_)
  intro J j jz
  obtain ⟨w,wi,wj⟩ : ∃ w,w∈I ∧ w∈J := by
    by_cases eq : I=J
    · exact ⟨x,ix,eq ▸ ix⟩
    obtain ⟨w,hw⟩ := isAP_nonempty (law.2 I (subset F 1 i) J (subset F 1 j) eq)
    exact ⟨w,Finset.mem_inter.mp hw⟩
  rw [segment i] at ix iy wi
  rw [segment j] at jz wj ⊢
  simp only [Finset.mem_Icc] at *
  omega

def blocked (n a k d w : ℕ) : Prop := k+2<a ∧ (n-w)/(a-k-2)<d

def barrier (F : Finset (Finset ℤ)) (n a k d : ℕ) :=
  (Ground n).filter fun x => blocked n a k d (zone F x).card

theorem segment_barrier (law : Legal (Ground n) F) (a k d : ℕ) :
    ∃ l r, barrier F n a k d=Finset.Icc l r := by
  let I := barrier F n a k d
  rcases I.eq_empty_or_nonempty with e|ne
  · exact ⟨1,0,e.trans (by decide)⟩
  refine ⟨Low I,High I,Finset.Subset.antisymm (fun y hy =>
    Finset.mem_Icc.mpr ⟨(low_spec ne).2 _ hy,(high_spec ne).2 _ hy⟩) ?_⟩
  intro y hy
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp hy
  obtain ⟨hl,lt,bl⟩ := Finset.mem_filter.mp (low_spec ne).1
  obtain ⟨hr,_,br⟩ := Finset.mem_filter.mp (high_spec ne).1
  refine Finset.mem_filter.mpr ⟨(mem_ground n _).mpr (by
    have := (mem_ground n _).mp hl
    have := (mem_ground n _).mp hr
    omega),lt,?_⟩
  rcases nested law l r with h|h
  · exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_left h _)) bl
  · exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_left h _)) br

theorem visible {P : Finset ℤ} (law : Legal (Ground n) F) (pos : 0<d)
    (sub : P⊆Ground n) (ap : APAt (d:ℤ) x P) (hit : x∈P) (a k : ℕ) :
    (P\barrier F n a k d).card≤(n-(barrier F n a k d).card)/d+2 := by
  let I := barrier F n a k d
  rcases I.eq_empty_or_nonempty with e|ne
  · have cap := CosetWindow.line_card (d:=d) (sub hit)
    have inc : P⊆CosetWindow.line n d x := fun y hy =>
      Finset.mem_filter.mpr ⟨sub hy,apAt_dvd_sub ap hit hy⟩
    have h := (Finset.card_le_card inc).trans cap
    have : I.card=0 := Finset.card_eq_zero.mpr e
    exact (Finset.card_le_card Finset.sdiff_subset).trans (by
      change P.card≤(n-I.card)/d+2
      rw [this,Nat.sub_zero]
      have : (n-1)/d≤n/d := Nat.div_le_div_right (by omega)
      omega)
  exact outside (Finset.card_pos.mpr ne) pos (sub hit) sub
    (fun _ hz => apAt_dvd_sub ap hit hz) (Finset.filter_subset _ _) le_rfl (segment_barrier law a k d)

theorem absent {S P : Finset ℤ} (law : Legal (Ground n) F) (hs : S∈F) (pos : 0<d)
    (core : MaximumAPCore S P) (ap : APAt (d:ℤ) y P) (hit : y∈P)
    (large : a+1≤P.card) (few : (S\P).card≤k) (mark : x∈S\P) :
    x∉barrier F n a k d := by
  intro h
  obtain ⟨hx,ha,more⟩ := Finset.mem_filter.mp h
  have need := SplitWindow.missed law hs core ap large few mark
  have room := outside (Finset.card_pos.mpr (show (zone F x).Nonempty from
    ⟨_,Finset.mem_insert_self ..⟩)) pos (law.1 S hs (core.1 hit))
    (core.1.trans (law.1 S hs)) (fun z hz => apAt_dvd_sub ap hit hz)
    (zone_sub law hx) le_rfl (zone_segment F x)
  have q := (Nat.div_lt_iff_lt_mul (by omega : 0<a-k-2)).mp more
  rw [Nat.mul_comm] at q
  have := (Nat.div_lt_iff_lt_mul pos).mpr q
  omega

#print axioms visible
end
end JSP233.VisibleWindow
