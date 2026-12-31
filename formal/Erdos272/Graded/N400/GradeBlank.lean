module

public import Erdos272.Graded.N400.GradeOverlap
public import Erdos272.Counting.N1800.CosetTail

@[expose] public section
namespace JSP233.GradeBlank
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {N d : ℕ} {F : Finset (Finset ℤ)}

/-- The endpoint pairs of actual progressions and the holes forced by
members missing their common segment lie in the same rectangle. -/
theorem holes (law : Legal (Ground N) F) (pos : 0<d) (nonempty : (StepAP F d).Nonempty) :
    ∃ K⊆Ground N, ∃ M : Finset (ℤ × ℤ), 1≤K.card ∧
      4*((StepAP F d).card+M.card)≤((N-1)/d+3-K.card)^2 ∧
      ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈M,p.1∈S ∧ p.2∈S ∧ p.1<p.2 := by
  let A := StepAP F d
  obtain ⟨c,cm,common⟩ := common_root law nonempty
  obtain ⟨U,u,ul⟩ := Finset.exists_max_image A Low nonempty
  obtain ⟨V,v,vr⟩ := Finset.exists_min_image A High nonempty
  let L := Low U
  let R := High V
  let W := line N d c
  have whole (S) (hs : S∈A) : S⊆W := by
    obtain ⟨p,ap⟩ := ap_at hs
    exact fun x hx => Finset.mem_filter.mpr ⟨law.1 S (subset _ _ hs) hx,apAt_dvd_sub ap (common S hs) hx⟩
  have ne (S) (hs : S∈A) : S.Nonempty := ⟨c,common S hs⟩
  have l := (low_spec (ne U u)).1
  have r := (high_spec (ne V v)).1
  have lc : L≤c := (low_spec (ne U u)).2 _ (common U u)
  have cr : c≤R := (high_spec (ne V v)).2 _ (common V v)
  let K := W.filter fun z => L≤z ∧ z≤R
  let X := W.filter fun z => z<L
  let Y := W.filter fun z => R<z
  have inc : K⊆Ground N := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have size : X.card+K.card+Y.card≤(N-1)/d+1 := by
    have mid : W.filter (fun z => ¬z<L)=K∪Y := by
      ext z
      simp only [K,Y,Finset.mem_union,Finset.mem_filter]
      by_cases hz : z∈W <;> simp [hz]
      omega
    have sep : Disjoint K Y := Finset.disjoint_left.mpr fun z hz hy =>
      (Finset.mem_filter.mp hy).2.not_ge (Finset.mem_filter.mp hz).2.2
    have eq := Finset.card_filter_add_card_filter_not (s:=W) (fun z => z<L)
    rw [mid,Finset.card_union_of_disjoint sep] at eq
    rw [Nat.add_assoc,show X.card+(K.card+Y.card)=W.card from eq]
    exact line_card cm
  let D := insert L X ×ˢ insert R Y
  let E := A.image fun S => (Low S,High S)
  have inside : E⊆D := by
    intro q hq
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_product.mpr ⟨?_,?_⟩
    · rcases (show Low S≤L from ul _ hs).eq_or_lt with e|b
      · exact Finset.mem_insert.mpr (.inl e)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨whole S hs (low_spec (ne S hs)).1,b⟩)
    · rcases (show R≤High S from vr _ hs).eq_or_lt with e|b
      · exact Finset.mem_insert.mpr (.inl e.symm)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨whole S hs (high_spec (ne S hs)).1,b⟩)
  have count : E.card=A.card := by
    apply Finset.card_image_of_injOn
    intro S hs T ht eq
    obtain ⟨p,hp⟩ := ap_at hs
    obtain ⟨q,hq⟩ := ap_at ht
    exact same_step_equal_of_endpoints (ne S hs) (ne T ht) hp hq (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  let M := (D\E).image fun p => (p.1-(d:ℤ),p.2+(d:ℤ))
  refine ⟨K,inc,M,Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨whole U u (common _ u),lc,cr⟩⟩,?_,?_⟩
  · have cells : A.card+M.card≤D.card := by
      rw [←count,Nat.add_comm]
      exact (Nat.add_le_add_right Finset.card_image_le _).trans_eq (Finset.card_sdiff_add_card_eq_card inside)
    have wide : D.card≤(X.card+1)*(Y.card+1) := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_insert_le ..) (Finset.card_insert_le ..)
    refine (Nat.mul_le_mul_left 4 (cells.trans wide)).trans (le_trans ?_
      (Nat.pow_le_pow_left (show X.card+1+(Y.card+1)≤(N-1)/d+3-K.card by omega) 2))
    exact_mod_cast (show 4*((X.card+1:ℝ)*(Y.card+1:ℝ))≤((X.card+1:ℝ)+(Y.card+1:ℝ))^2 by
      nlinarith only [sq_nonneg ((X.card:ℝ)-Y.card)])
  intro S hs away
  have out (z) (hz : z∈S) (zw : z∈W) : z<L ∨ R<z := by
    by_contra! h
    exact away ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨zw,h⟩⟩⟩
  have left : (S∩X).Nonempty := by
    obtain ⟨x,hx⟩ := meets_of_mem law (subset F d v) (ne _ v) S hs
    obtain ⟨xs,xv⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨xs,Finset.mem_filter.mpr ⟨whole _ v xv,
      (out x xs (whole _ v xv)).resolve_right (not_lt_of_ge ((high_spec (ne V v)).2 _ xv))⟩⟩⟩
  have right : (S∩Y).Nonempty := by
    obtain ⟨y,hy⟩ := meets_of_mem law (subset F d u) (ne _ u) S hs
    obtain ⟨ys,yu⟩ := Finset.mem_inter.mp hy
    exact ⟨y,Finset.mem_inter.mpr ⟨ys,Finset.mem_filter.mpr ⟨whole _ u yu,
      (out y ys (whole _ u yu)).resolve_left (not_lt_of_ge ((low_spec (ne U u)).2 _ yu))⟩⟩⟩
  let x := High (S∩X)
  let y := Low (S∩Y)
  obtain ⟨xs,hx⟩ := Finset.mem_inter.mp (high_spec left).1
  obtain ⟨ys,hy⟩ := Finset.mem_inter.mp (low_spec right).1
  obtain ⟨xw,xl⟩ := Finset.mem_filter.mp hx
  obtain ⟨yw,ry⟩ := Finset.mem_filter.mp hy
  change x<L at xl
  change R<y at ry
  have shift {a b : ℤ} (ha : a∈W) (hb : b∈W) (lt : a<b) :
      a+(d:ℤ)≤b ∧ a+d∈W ∧ b-(d:ℤ)∈W := by
    obtain ⟨am,da⟩ := Finset.mem_filter.mp ha
    obtain ⟨bm,db⟩ := Finset.mem_filter.mp hb
    have len := Int.le_of_dvd (show 0<b-a by omega)
      (show (d:ℤ)∣b-a by rw [show b-a=b-c-(a-c) by omega]; exact dvd_sub db da)
    have := (mem_ground N a).mp am
    have := (mem_ground N b).mp bm
    refine ⟨by omega,Finset.mem_filter.mpr ⟨(mem_ground _ _).mpr (by omega),?_⟩,
      Finset.mem_filter.mpr ⟨(mem_ground _ _).mpr (by omega),?_⟩⟩
    · rw [show a+(d:ℤ)-c=a-c+d by omega]; exact dvd_add da dvd_rfl
    · rw [show b-(d:ℤ)-c=b-c-d by omega]; exact dvd_sub db dvd_rfl
  obtain ⟨le,lm,_⟩ := shift xw (whole U u l) xl
  obtain ⟨ge,_,rm⟩ := shift (whole V v r) yw ry
  change x+(d:ℤ)≤L at le
  change R+(d:ℤ)≤y at ge
  refine ⟨(x,y),Finset.mem_image.mpr ⟨(x+(d:ℤ),y-(d:ℤ)),Finset.mem_sdiff.mpr ⟨?_,?_⟩,by simp⟩,
    xs,ys,by change x<y;omega⟩
  · apply Finset.mem_product.mpr
    constructor
    · rcases le.eq_or_lt with e|b
      · exact Finset.mem_insert.mpr (.inl e)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨lm,b⟩)
    · rcases (show R≤y-(d:ℤ) by omega).eq_or_lt with e|b
      · exact Finset.mem_insert.mpr (.inl e.symm)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨rm,b⟩)
  intro h
  obtain ⟨T,ht,e⟩ := Finset.mem_image.mp h
  have eq := Prod.mk.inj e
  obtain ⟨z,hz⟩ := meets_of_mem law (subset F d ht) (ne _ ht) S hs
  obtain ⟨zs,zt⟩ := Finset.mem_inter.mp hz
  have zw := whole _ ht zt
  rcases out z zs zw with a|a
  · have := (high_spec left).2 z (Finset.mem_inter.mpr ⟨zs,Finset.mem_filter.mpr ⟨zw,a⟩⟩)
    have := (low_spec (ne T ht)).2 z zt
    dsimp [x,y] at eq
    omega
  have := (low_spec right).2 z (Finset.mem_inter.mpr ⟨zs,Finset.mem_filter.mpr ⟨zw,a⟩⟩)
  have := (high_spec (ne T ht)).2 z zt
  dsimp [x,y] at eq
  omega

end JSP233.GradeBlank
