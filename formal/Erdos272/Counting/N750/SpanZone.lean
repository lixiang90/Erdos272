module

public import Erdos272.Counting.N750.SpanArea
public import Erdos272.Counting.N1000.VisibleZone

@[expose] public section
namespace JSP233.SpanWindow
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


open SpanArea (trim acceptable)
def share (n t r : ℕ) := min 4050 (9000*(n-((n-1)/t)*r)/n)

abbrev upgrade (n a k : ℕ) := acceptable n (share n a (a-k-1)) ((k+2)*((n-1)/a))
def radius (n a k : ℕ) := if upgrade n a k then a-k-1 else a-k-2
def cutoff (n a k : ℕ) := if upgrade n a k then (k+2)*((n-1)/a) else 0

theorem monoTrim {u v : ℕ} (h : u≤v) (δ : ℕ) : trim δ u≤trim δ v := by
  unfold trim
  split_ifs <;> omega

abbrev blocked (n a k d w : ℕ) : Prop :=
  0<radius n a k ∧ (n-trim (cutoff n a k) w)/radius n a k<d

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
  · exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_left (monoTrim h _) _)) bl
  · exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_left (monoTrim h _) _)) br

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

/-- If the core crosses both ends of a long interval, it fills at least
k+2 of its sites. Thus the unmarked exterior uses only one side. -/
private theorem oneSide {P I : Finset ℤ} (pos : 0<d) (tg : y∈Ground n)
    (sub : P⊆Ground n) (ap : APAt (d:ℤ) y P) (hit : y∈P) (ig : I⊆Ground n)
    (len : (k+2)*d≤I.card) (seg : ∃ l r, I=Finset.Icc l r) (few : (P∩I).card≤k+1) :
    (P\I).card≤(n-I.card)/d+1 := by
  have line : ∀ z∈P,(d:ℤ)∣z-y := fun _ hz => apAt_dvd_sub ap hit hz
  have hw : 0<(k+2)*d := by positivity
  obtain ⟨l,r,rfl⟩ := seg
  rw [Int.card_Icc] at len ⊢
  have low := (mem_ground n l).mp (ig (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩))
  have high := (mem_ground n r).mp (ig (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have part (Q : Finset ℤ) (inc : Q⊆P) (u v : ℕ)
      (fit : ∀ z∈Q,(u:ℤ)≤z ∧ z≤v) : Q.card≤(v-u)/d+1 := by
    have inj : Set.InjOn Int.toNat (Q : Set ℤ) := by
      intro i hi j hj eq
      have := fit i hi
      have := fit j hj
      omega
    rw [←Finset.card_image_of_injOn inj]
    apply APExterior50.actual_residue_interval_card (a:=y.toNat)
    · intro j hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have := fit z hz
      exact Finset.mem_Icc.mpr (by omega)
    · intro j hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      apply Nat.modEq_of_dvd
      have := fit z hz
      have := (mem_ground n _).mp tg
      rw [Int.toNat_of_nonneg (by omega : 0≤z),Int.toNat_of_nonneg (by omega : 0≤y)]
      exact line z (inc hz)
  by_cases left : ∀ z∈P,l≤z
  · apply (part _ Finset.sdiff_subset r.toNat n (by
      intro z hz
      obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hz
      have := left z h
      have := (mem_ground n z).mp (sub h)
      rw [Finset.mem_Icc] at g
      omega)).trans
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
  push Not at left
  obtain ⟨u,hu,ul⟩ := left
  have right (v) (hv : v∈P) : v≤r := by
    by_contra! rv
    let c := l+(u-l)%(d:ℤ)
    have cl : l≤c := le_add_of_nonneg_right (Int.emod_nonneg _ (by omega))
    have cr : c<l+(d:ℤ) := add_lt_add_right (Int.emod_lt_of_pos _ (by omega)) _
    have div : (d:ℤ)∣c-u := by
      use -((u-l)/(d:ℤ))
      unfold c
      rw [Int.emod_def]
      ring
    let f (j : ℕ) := c+(j:ℤ)*d
    have map : Set.MapsTo f (Finset.range (k+2)) ↑(P∩Finset.Icc l r : Finset ℤ) := by
      intro j hj
      have le := Nat.mul_le_mul_right d (Finset.mem_range.mp hj)
      rw [Nat.succ_mul] at le
      have jj : (j:ℤ)*d+d≤r-l+1 := by
        have : j*d+d≤(r+1-l).toNat := by omega
        rw [←Nat.cast_mul,←Nat.cast_add]
        omega
      have fl : l≤f j := cl.trans (le_add_of_nonneg_right (by positivity))
      have fr : f j≤r := by unfold f; omega
      refine Finset.mem_inter.mpr ⟨apAt_fill ap hu hv (by omega) (by omega) ?_,
        Finset.mem_Icc.mpr ⟨fl,fr⟩⟩
      rw [show f j-u=c-u+(j:ℤ)*d by unfold f; ring]
      exact dvd_add div (dvd_mul_left ..)
    have inj : Set.InjOn f (Finset.range (k+2) : Set ℕ) := by
      intro i hi j hj eq
      have e : (i:ℤ)=(j:ℤ) := mul_right_cancel₀ (by omega : (d:ℤ)≠0) (add_left_cancel eq)
      omega
    have := Finset.card_le_card_of_injOn f map inj
    rw [Finset.card_range] at this
    omega
  apply (part _ Finset.sdiff_subset 1 l.toNat (by
    intro z hz
    obtain ⟨h,g⟩ := Finset.mem_sdiff.mp hz
    have := right z h
    have := (mem_ground n z).mp (sub h)
    rw [Finset.mem_Icc] at g
    omega)).trans
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _

theorem absent {S P : Finset ℤ} (law : Legal (Ground n) F) (hs : S∈F) (pos : 0<d) (fits : d*a<n)
    (core : MaximumAPCore S P) (ap : APAt (d:ℤ) y P) (hit : y∈P)
    (large : a+1≤P.card) (few : (S\P).card≤k) (mark : x∈S\P) :
    x∉barrier F n a k d := by
  intro h
  obtain ⟨hx,ha,more⟩ := Finset.mem_filter.mp h
  by_cases good : upgrade n a k
  swap
  · simp only [radius,cutoff,ite_eq_right good,trim,zero_le,ite_true] at ha more
    exact VisibleWindow.absent law hs pos core ap hit large few mark
      (Finset.mem_filter.mpr ⟨hx,by omega,more⟩)
  simp only [radius,cutoff,ite_eq_left good] at ha more
  have lt := (Nat.div_lt_iff_lt_mul ha).mp more
  have need := SplitWindow.missed law hs core ap large few mark
  have ok := SplitWindow.missed law hs core ap
    (show P.card-1+1≤P.card by omega) few mark
  have := Finset.card_sdiff_add_card_inter P (zone F x)
  unfold trim at lt
  split at lt
  · next big =>
    have cap := (Nat.le_div_iff_mul_le (show 0<a by omega)).mpr (show d*a≤n-1 by omega)
    have room := oneSide pos (law.1 S hs (core.1 hit)) (core.1.trans (law.1 S hs))
      ap hit (zone_sub law hx) ((Nat.mul_le_mul_left (k+2) cap).trans big) (zone_segment F x) (by omega)
    rw [Nat.mul_comm] at lt
    have := (Nat.div_lt_iff_lt_mul pos).mpr lt
    omega
  · have := Nat.mul_le_mul_left d (show a-k-1≤a by omega)
    omega

#print axioms absent
end
end JSP233.SpanWindow
