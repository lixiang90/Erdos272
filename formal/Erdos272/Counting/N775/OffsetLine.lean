module

public import Erdos272.Counting.N1160.TwinClass
public import Erdos272.Geometry.N20258.OffGridPool20258

@[expose] public section
namespace JSP233.OffsetLine
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open CosetWindow (line line_card)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

def cost (a w : ℕ) := if w≤2*a then w else 4*w+2*w/(a+1)

/-- All members on one lattice line. At most one mark occurs more
than four times. Indeed, erase cores containing the opposite mark.
The remaining two classes intersect across classes in their cores.
The earliest right endpoint in either class lies in every opposite core. -/
theorem bound {n d a : ℕ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (legal : Legal (Ground n) A) (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,a+1≤(P S).card)
    (one : ∀ S∈A,(S\P S).card=1)
    (phase : ∀ S∈A,∀ x∈S,∀ y∈S,(d:ℤ)∣y-x) :
    A.card≤cost a ((n-1)/d+1) := by
  classical
  rcases A.eq_empty_or_nonempty with emp|⟨R,hr⟩
  · simp [emp]
  have ne (S) (hs : S∈A) := isAP_nonempty (core S hs).2.1
  obtain ⟨z,hz⟩ := (ne R hr).mono (core R hr).1
  let Q := line n d z
  let w := (n-1)/d+1
  have size : Q.card≤w := line_card (legal.1 R hr hz)
  have meet (S) (hs : S∈A) (T) (ht : T∈A) : (S∩T).Nonempty := by
    by_cases eq : S=T
    · subst T; simpa using (ne S hs).mono (core S hs).1
    exact isAP_nonempty (legal.2 S hs T ht eq)
  have subQ (S) (hs : S∈A) : S⊆Q := by
    obtain ⟨t,ht⟩ := meet R hr S hs
    obtain ⟨tr,ts⟩ := Finset.mem_inter.mp ht
    intro y hy
    refine Finset.mem_filter.mpr ⟨legal.1 S hs hy,?_⟩
    rw [show y-z=y-t+(t-z) by omega]
    exact dvd_add (phase S hs t ts y hy) (phase R hr z hz t tr)
  let H (x : ℤ) := A.filter fun S => x∈S\P S
  have inc (x) : H x⊆A := Finset.filter_subset _ _
  have mark {S x} (h : S∈H x) : x∈S\P S := (Finset.mem_filter.mp h).2
  have onlyMark {S x} (h : S∈H x) {y} (hy : y∈S) (diff : y≠x) : y∈P S := by
    by_contra out
    exact diff ((Finset.card_le_one.mp (one S (inc x h)).le) y (Finset.mem_sdiff.mpr ⟨hy,out⟩) x (mark h))
  have short (x) (sm : w≤2*a) : (H x).card≤1 := by
    apply Finset.card_le_one.mpr
    intro S hs T ht
    by_contra neq
    have s := inc x hs
    have t := inc x ht
    have uq : P S∪P T⊆Q.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_,?_⟩
      · rintro rfl
        exact (Finset.mem_union.mp hy).elim (Finset.mem_sdiff.mp (mark hs)).2 (Finset.mem_sdiff.mp (mark ht)).2
      exact (Finset.union_subset ((core S s).1.trans (subQ S s)) ((core T t).1.trans (subQ T t))) hy
    have pos := Finset.card_pos.mpr (show Q.Nonempty from ⟨x,subQ S s (Finset.mem_sdiff.mp (mark hs)).1⟩)
    have bound := Finset.card_le_card uq
    rw [Finset.card_erase_of_mem (subQ S s (Finset.mem_sdiff.mp (mark hs)).1)] at bound
    have card := Finset.card_union_add_card_inter (P S) (P T)
    have l := large S s
    have r := large T t
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(P S∩P T).card by omega)
    obtain ⟨p,first⟩ := step S s
    obtain ⟨q,second⟩ := step T t
    have cap := MarkedCoreEnds20258.marked_overlap legal s t neq
      (maximum_core_is_maximal (core S s)) (core T t).1
      (apAt_rebase first (Finset.mem_inter.mp hy).1) (apAt_rebase second (Finset.mem_inter.mp hy).2)
      (mark hs) (Finset.mem_sdiff.mp (mark ht)).1 (one S s).le
      (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
      (fun U ap i => (core S s).2.2 U i ap)
    norm_num at cap
    omega
  have pair (x y) : ((H x).filter (fun S => y∈P S)).card≤2 := by
    let G := (H x).filter fun S => y∈P S
    have sub : G⊆A := (Finset.filter_subset _ _).trans (inc x)
    have hit (S) (hs : S∈G) : y∈P S := (Finset.mem_filter.mp hs).2
    have legalG : Legal (Ground n) G := ⟨fun S hs => legal.1 S (sub hs),
      fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
    have bound := ResidualOccupancy208.actual_cumulative_occupancy (b:=2) legalG (by decide : 2≤2) P
      (fun S hs => maximum_core_is_maximal (core S (sub hs))) (fun S hs => by
        obtain ⟨p,ap⟩ := step S (sub hs)
        exact apAt_rebase ap (hit S hs)) hit (fun S hs => large S (sub hs))
      (fun S hs R ap i => (core S (sub hs)).2.2 R i ap) (fun _ => StepClass208.ratio_two) x
    apply (Finset.card_le_card ?_).trans (bound.trans ?_)
    · intro S hs
      exact Finset.mem_filter.mpr ⟨hs,mark (Finset.mem_filter.mp hs).1,by rw [one S (sub hs)]; decide⟩
    · split_ifs <;> omega
  have rare (x y : ℤ) (diff : x≠y) : (H x).card≤4 ∨ (H y).card≤4 := by
    let B x y := (H x).filter fun S => y∉S
    let G := B x y ∪ B y x
    have reduce (u v) (uv : u≠v) (h : (B u v).card≤2) : (H u).card≤4 := by
      have incl : H u⊆B u v ∪ ((H u).filter (fun S => v∈P S)) := by
        intro S hs
        by_cases e : v∈S
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,onlyMark hs e uv.symm⟩)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs,e⟩)
      exact (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add h (pair u v)))
    by_cases sm : (B x y).card≤2
    · exact .inl (reduce x y diff sm)
    obtain ⟨S,hs,first⟩ := Finset.exists_min_image G (fun S => High (P S))
      ((Finset.card_pos.mp (show 0<(B x y).card by omega)).mono Finset.subset_union_left)
    have save (u v) (uv : u≠v) (h : S∈B u v) (sub : B v u⊆G) : (H v).card≤4 := by
      apply reduce v u uv.symm
      apply (Finset.card_le_card ?_).trans (pair v (High (P S)))
      intro T ht
      obtain ⟨s,miss⟩ := Finset.mem_filter.mp h
      obtain ⟨t,away⟩ := Finset.mem_filter.mp ht
      have sn := inc u s
      have tn := inc v t
      obtain ⟨p,ap⟩ := step S sn
      obtain ⟨q,aq⟩ := step T tn
      refine Finset.mem_filter.mpr ⟨t,CoreCleanup208.same_step_intersection_high ap aq
        (ne S sn) (ne T tn) (first T (sub ht)) ?_⟩
      obtain ⟨j,hj⟩ := meet S sn T tn
      obtain ⟨js,jt⟩ := Finset.mem_inter.mp hj
      exact ⟨j,Finset.mem_inter.mpr ⟨onlyMark s js (by rintro rfl; exact away jt),
        onlyMark t jt (by rintro rfl; exact miss js)⟩⟩
    rcases Finset.mem_union.mp hs with a|b
    · exact .inr (save x y diff a Finset.subset_union_right)
    · exact .inl (save y x diff.symm b Finset.subset_union_left)
  have total : A.card=∑ x∈Q,(H x).card := by
    rw [←ResidualPool208.incidence_identity A Q (fun S => S\P S)
      (fun S hs => Finset.sdiff_subset.trans (subQ S hs))]
    simp [Finset.sum_congr (s₂:=A) rfl one]
  rw [total]
  change _≤cost a w
  unfold cost
  split
  · next small =>
    exact (Finset.sum_le_sum (s:=Q) (fun x _ => short x small)).trans
      (show (∑ _x∈Q,1)≤w by simpa using size)
  by_cases heavy : ∃ x∈Q,4<(H x).card
  swap
  · push Not at heavy
    have h := Finset.sum_le_sum heavy
    rw [Finset.sum_const,smul_eq_mul] at h
    exact h.trans ((show Q.card*4≤4*w by omega).trans (Nat.le_add_right ..))
  obtain ⟨x,hx,big⟩ := heavy
  have other := Finset.sum_le_sum (s:=Q.erase x) (fun y hy =>
    (rare x y (Finset.mem_erase.mp hy).1.symm).resolve_left (not_le.mpr big))
  rw [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx] at other
  have cap : (H x).card≤2*w/(a+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos a)).mpr
    calc
      _ = ∑ _S∈H x,(a+1) := by simp
      _ ≤ ∑ S∈H x,(P S).card := Finset.sum_le_sum (fun S hs => large S (inc x hs))
      _ ≤ 2*Q.card := ResidualPool208.incidence_capacity _ _ P _
        (fun S hs => (core S (inc x hs)).1.trans (subQ S (inc x hs))) (fun y _ => pair x y)
      _ ≤ _ := Nat.mul_le_mul_left _ size
  rw [←Finset.add_sum_erase _ _ hx]
  omega

#print axioms bound
end JSP233.OffsetLine
