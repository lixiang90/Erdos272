module

public import Erdos272.Graded.N339.GradeRim

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}

def Clamped (d : ℕ) (p : ℤ × ℤ) (S : Finset ℤ) :=
  p.1∈S ∧ p.2∈S ∧ ∀ z∈S,p.1<z → z<p.2 → ¬(d:ℤ)∣z-p.1

def Inside (n r d : ℕ) (c : ℤ) (p : ℤ × ℤ) :=
  p.1∈middle n r ∧ p.2∈middle n r ∧ p.1<c ∧ c<p.2 ∧
    (d:ℤ)∣c-p.1 ∧ (d:ℤ)∣p.2-c

theorem central_size {M : ℕ} {c : ℤ} {W : Finset ℤ}
    (pos : 0<d) (nonempty : W.Nonempty) (sub : W⊆middle n (M*d))
    (hc : 0≤c) (line : ∀ z∈W,(d:ℤ)∣z-c) :
    W.card+2*M≤(n-1)/d+1 := by
  obtain ⟨z,hz⟩ := nonempty
  have zc := Finset.mem_Icc.mp (sub hz)
  have size := between (a:=M*d+1) (b:=n-M*d) hc (fun t h => by
    have := Finset.mem_Icc.mp (sub h)
    omega) line
  have le : (n-M*d-(M*d+1))/d+2*M≤(n-1)/d := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.add_mul,Nat.mul_assoc 2]
    have := Nat.div_mul_le_self (n-M*d-(M*d+1)) d
    omega
  omega

/-- Count holes inside the trimmed line. The two closest points
straddling the common segment are consecutive on that line. -/
theorem windows {M : ℕ} (law : Legal (Ground n) F) (pos : 0<d) (rd : r≤M*d)
    (nonempty : (coreRows F n d M).Nonempty) :
    ∃ c : ℤ, ∃ K⊆Ground n, ∃ J : Finset (ℤ × ℤ), 1≤K.card ∧
      4*((coreRows F n d M).card+J.card)≤((n-1)/d+2-2*M+1-K.card)^2 ∧
      (∀ p∈J,Inside n r d c p) ∧
      ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈J,Clamped d p S := by
  let A := coreRows F n d M
  have incA : A⊆StepAP F d := Finset.filter_subset ..
  obtain ⟨c,cm,all⟩ := common_root law (nonempty.mono incA)
  have common (S) (hs : S∈A) := all S (incA hs)
  obtain ⟨U,u,ul⟩ := Finset.exists_max_image A Low nonempty
  obtain ⟨V,v,vr⟩ := Finset.exists_min_image A High nonempty
  let L := Low U
  let R := High V
  let W := (middle n (M*d)).filter fun z => (d:ℤ)∣z-c
  have whole (S) (hs : S∈A) : S⊆W := by
    obtain ⟨p,ap⟩ := ap_at (incA hs)
    exact fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).2 hx,apAt_dvd_sub ap (common S hs) hx⟩
  have slot {z} (hz : z∈W) : z∈middle n r := by
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_Icc.mpr (by omega)
  have small : W⊆Ground n := by
    intro z hz
    have := Finset.mem_Icc.mp (slot hz)
    exact (mem_ground n z).mpr (by omega)
  have room := central_size pos (show W.Nonempty from ⟨c,whole U u (common U u)⟩)
    (show W⊆middle n (M*d) from Finset.filter_subset ..)
    (c:=c) (by have := (mem_ground n _).mp cm;omega)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have ne (S) (hs : S∈A) : S.Nonempty := ⟨c,common S hs⟩
  have l := (low_spec (ne U u)).1
  have hR := (high_spec (ne V v)).1
  have lc : L≤c := (low_spec (ne U u)).2 _ (common U u)
  have cr : c≤R := (high_spec (ne V v)).2 _ (common V v)
  let K := W.filter fun z => L≤z ∧ z≤R
  let X := W.filter fun z => z<L
  let Y := W.filter fun z => R<z
  have inc : K⊆Ground n := (Finset.filter_subset _ _).trans small
  have size : X.card+K.card+Y.card≤(n-1)/d+1-2*M := by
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
    omega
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
  have count : E.card=A.card := endpoints incA
  let B := (D\E).image fun p => (p.1-(d:ℤ),p.2+(d:ℤ))
  let J := B.filter (Inside n r d c)
  have cc : J.card≤(D\E).card := (Finset.card_filter_le ..).trans Finset.card_image_le
  refine ⟨c,K,inc,J,Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨whole U u (common _ u),lc,cr⟩⟩,
    ?_,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · have cells : A.card+J.card≤D.card := by
      rw [←count,Nat.add_comm]
      exact (Nat.add_le_add_right cc _).trans_eq (Finset.card_sdiff_add_card_eq_card inside)
    have wide : D.card≤(X.card+1)*(Y.card+1) := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (Finset.card_insert_le ..) (Finset.card_insert_le ..)
    refine (Nat.mul_le_mul_left 4 (cells.trans wide)).trans (le_trans ?_
      (Nat.pow_le_pow_left (show X.card+1+(Y.card+1)≤(n-1)/d+2-2*M+1-K.card by omega) 2))
    exact_mod_cast (show 4*((X.card+1:ℝ)*(Y.card+1:ℝ))≤((X.card+1:ℝ)+(Y.card+1:ℝ))^2 by
      nlinarith only [sq_nonneg ((X.card:ℝ)-Y.card)])
  intro S hs away
  have out (z) (hz : z∈S) (zw : z∈W) : z<L ∨ R<z := by
    by_contra! h
    exact away ⟨z,Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨zw,h⟩⟩⟩
  have left : (S∩X).Nonempty := by
    obtain ⟨x,hx⟩ := meets_of_mem law (subset F d (incA v)) (ne _ v) S hs
    obtain ⟨xs,xv⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_inter.mpr ⟨xs,Finset.mem_filter.mpr ⟨whole _ v xv,
      (out x xs (whole _ v xv)).resolve_right (not_lt_of_ge ((high_spec (ne V v)).2 _ xv))⟩⟩⟩
  have right : (S∩Y).Nonempty := by
    obtain ⟨y,hy⟩ := meets_of_mem law (subset F d (incA u)) (ne _ u) S hs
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
    have := Finset.mem_Icc.mp am
    have := Finset.mem_Icc.mp bm
    refine ⟨by omega,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),?_⟩⟩
    · rw [show a+(d:ℤ)-c=a-c+d by omega]; exact dvd_add da dvd_rfl
    · rw [show b-(d:ℤ)-c=b-c-d by omega]; exact dvd_sub db dvd_rfl
  obtain ⟨le,lm,_⟩ := shift xw (whole U u l) xl
  obtain ⟨ge,_,rm⟩ := shift (whole V v hR) yw ry
  change x+(d:ℤ)≤L at le
  change R+(d:ℤ)≤y at ge
  have guard : Inside n r d c (x,y) := by
    have dx := (Finset.mem_filter.mp xw).2
    refine ⟨slot xw,slot yw,lt_of_lt_of_le xl lc,lt_of_le_of_lt cr ry,?_,(Finset.mem_filter.mp yw).2⟩
    change (d:ℤ)∣c-x
    rw [←neg_sub]
    exact dvd_neg.mpr dx
  have bracket : Clamped d (x,y) S := by
    refine ⟨xs,ys,?_⟩
    intro z hz leftz rightz dz
    change x<z at leftz
    change z<y at rightz
    have zw : z∈W := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,?_⟩
      · have a := Finset.mem_Icc.mp (Finset.mem_filter.mp xw).1
        have b := Finset.mem_Icc.mp (Finset.mem_filter.mp yw).1
        change ((M*d:ℕ):ℤ)+1≤x ∧ x≤(n:ℤ)-↑(M*d) at a
        change ((M*d:ℕ):ℤ)+1≤y ∧ y≤(n:ℤ)-↑(M*d) at b
        omega
      rw [show z-c=z-x+(x-c) by omega]
      exact dvd_add dz (Finset.mem_filter.mp xw).2
    rcases out z hz zw with l|g
    · exact leftz.not_ge ((high_spec left).2 z (Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨zw,l⟩⟩))
    exact rightz.not_ge ((low_spec right).2 z (Finset.mem_inter.mpr ⟨hz,Finset.mem_filter.mpr ⟨zw,g⟩⟩))
  refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(x+(d:ℤ),y-(d:ℤ)),Finset.mem_sdiff.mpr ⟨?_,?_⟩,by simp⟩,guard⟩,bracket⟩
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
  obtain ⟨z,hz⟩ := meets_of_mem law (subset F d (incA ht)) (ne _ ht) S hs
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

end JSP233.GradeCorner
