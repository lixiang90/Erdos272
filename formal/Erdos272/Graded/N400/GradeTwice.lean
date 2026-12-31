module

public import Erdos272.Graded.N400.GradeSolo

@[expose] public section
namespace JSP233.GradeTwice
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112
open scoped Classical
set_option autoImplicit false

variable {d e t w x : ℤ} {P Q R S T : Finset ℤ} {G : Finset ℤ} {F : Finset (Finset ℤ)}
  {a k : ℕ}

private theorem tiled (hp : APAt d t P) (hq : APAt e t Q) (dv : d∣e) :
    APAt e t (P∩Q) := by
  obtain ⟨_,l,r,f⟩ := hp
  obtain ⟨pe,u,v,g⟩ := hq
  refine ⟨pe,max l u,min r v,fun z => ?_⟩
  simp only [Finset.mem_inter,f,g,max_le_iff,le_min_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2.1,h.2.2.1⟩,h.2.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1.1,dv.trans h.2.2⟩,h.1.2,h.2.1.2,h.2.2⟩⟩

/-- At a shared mark use the actual intersection as the second progression.
The core with the larger step supplies the defect bound. -/
theorem overlap (law : Legal G F) (hs : S∈F) (ht : T∈F) (ne : S≠T)
    (inc : P⊆S) (core : MaximumAPCore T Q) (hp : APAt d t P) (hq : APAt e w Q)
    (dv : d∣e) (hit : x∈S) (mark : x∈T\Q) (few : (T\Q).card≤k) :
    (P∩Q).card≤k+1 := by
  rcases (P∩Q).eq_empty_or_nonempty with empty|⟨z,hz⟩
  · simp [empty]
  obtain ⟨zp,zq⟩ := Finset.mem_inter.mp hz
  have cap := MarkedCoreEnds20258.marked_overlap law ht hs ne.symm
    (maximum_core_is_maximal core) (Finset.inter_subset_left.trans inc)
    (apAt_rebase hq zq) (tiled (apAt_rebase hp zp) (apAt_rebase hq zq) dv)
    mark hit few (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
    (fun U hu i => core.2.2 U i hu)
  rw [Finset.inter_eq_right.mpr Finset.inter_subset_right] at cap
  simpa using cap

private theorem gap {u v : ℤ} (hp : APAt d t P) (hq : APAt e w Q) (dv : d∣e)
    (cap : (P∩Q).card≤k+1) (up : u∈P) (uq : u∈Q) (vp : v∈P) (vq : v∈Q) :
    v-u≤e*k := by
  have h := tiled (apAt_rebase hp up) (apAt_rebase hq uq) dv
  have hu := Finset.mem_inter.mpr ⟨up,uq⟩
  have hv := Finset.mem_inter.mpr ⟨vp,vq⟩
  have hi := Finset.le_max' _ _ hv
  have lo := Finset.min'_le _ _ hu
  have span := apAt_span_eq h ⟨_,hu⟩
  have := mul_le_mul_of_nonneg_left (show ((P∩Q).card:ℤ)-1≤k by omega) hq.1.le
  omega

private theorem width {l r : ℤ} (hp : APAt d t P) (hl : l∈P) (_hr : r∈P)
    (ends : ∀ z∈P,l≤z ∧ z≤r) (long : 3*k+3≤P.card) :
    d*(3*(k:ℤ)+2)≤r-l := by
  have span := apAt_span_eq hp ⟨_,hl⟩
  have a := (ends _ (Finset.min'_mem _ ⟨_,hl⟩)).1
  have b := (ends _ (Finset.max'_mem _ ⟨_,hl⟩)).2
  have := mul_le_mul_of_nonneg_left (show 3*(k:ℤ)+2≤(P.card:ℤ)-1 by omega) hp.1.le
  omega

/-- If two spans on one d-line overlap, a short common part forces an
endpoint of one to be within 2k+1 steps of the far endpoint of the other. -/
private theorem narrow {l r u v : ℤ} (hp : APAt d t P) (hq : APAt (2*d) w Q)
    (hl : l∈P) (hr : r∈P) (hu : u∈Q) (hv : v∈Q) (align : d∣u-l)
    (lp : d*(3*(k:ℤ)+2)≤r-l) (lq : 2*d*(3*(k:ℤ)+2)≤v-u) (pos : 0<k)
    (cap : (P∩Q).card≤k+1) :
    r<u+2*d*(k+1) ∨ v<l+2*d*(k+1) := by
  have pd := hp.1
  have pk := mul_le_mul_of_nonneg_left (show (1:ℤ)≤k by omega) pd.le
  by_contra! h
  obtain ⟨a,b⟩ := h
  let z := 2*d*((k:ℤ)+1)
  have dv : d∣2*d := dvd_mul_left ..
  have ext : z≤v-u := by unfold z; linarith
  have far : z+d≤r-l := by unfold z; linarith
  have find : ∃ s : ℤ,l≤s ∧ s+z≤r ∧ u≤s ∧ s+z≤v ∧ 2*d∣s-u := by
    by_cases left : l≤u
    · exact ⟨u,left,a,le_rfl,by omega,by simp⟩
    by_cases right : v≤r
    · refine ⟨v-z,by unfold z; omega,by omega,by omega,by omega,?_⟩
      rw [show v-z-u=v-u-z by ring]
      exact dvd_sub (apAt_dvd_sub hq hu hv) (dvd_mul_right ..)
    have even : 2*d∣l-u ∨ 2*d∣l+d-u := by
      obtain ⟨i,eq⟩ := align
      rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with h|h
      · exact Or.inl ⟨-(i/2),by linear_combination -eq - d*h⟩
      · exact Or.inr ⟨-(i/2),by linear_combination -eq - d*h⟩
    rcases even with e|e
    · exact ⟨l,by omega,by omega,by omega,by omega,e⟩
    exact ⟨l+d,by omega,by omega,by omega,by omega,e⟩
  obtain ⟨s,a1,a2,b1,b2,h⟩ := find
  have fill {y : ℤ} (ys : s≤y) (yt : y≤s+z) (step : 2*d∣y-u) : y∈P ∧ y∈Q := by
    refine ⟨apAt_fill hp hl hr (by omega) (by omega) ?_,apAt_fill hq hu hv (by omega) (by omega) step⟩
    rw [show y-l=y-u+(u-l) by ring]
    exact dvd_add (dv.trans step) align
  have nz : 0≤z := by unfold z; positivity
  obtain ⟨sp,sq⟩ := fill le_rfl (by omega) h
  obtain ⟨yp,yq⟩ := fill (by omega) le_rfl (by
    rw [show s+z-u=s-u+z by ring]
    exact dvd_add h (dvd_mul_right ..))
  have := gap hp hq dv cap sp sq yp yq
  unfold z at this
  linarith

def Before (f : ℤ → ℤ) (P Q : Finset ℤ) := ∀ i∈P,∀ j∈Q,f i<f j

def Apart (f : ℤ → ℤ) (P Q : Finset ℤ) := Before f P Q ∨ Before f Q P

private theorem same (hp : APAt d t P) (hr : APAt d t R) (hq : APAt (2*d) w Q)
    (tp : t∈P) (tr : t∈R) (wq : w∈Q) (align : d∣w-t) (pos : 0<k)
    (lp : 3*k+3≤P.card) (lr : 3*k+3≤R.card) (lq : 3*k+3≤Q.card)
    (pair : (P∩R).card≤k+1) (pq : (P∩Q).card≤k+1) (rq : (R∩Q).card≤k+1) :
    Apart id P Q ∨ Apart id R Q := by
  obtain ⟨l,r,hl,_,hr',ep,_⟩ := apAt_adjacent_min hp (by omega)
  obtain ⟨i,j,hi,_,hj,er,_⟩ := apAt_adjacent_min hr (by omega)
  obtain ⟨u,v,hu,_,hv,eq,_⟩ := apAt_adjacent_min hq (by omega)
  have points : ∀ z∈Q,d∣z-t := by
    intro z hz
    rw [show z-t=z-w+(w-t) by ring]
    exact dvd_add ((show d∣2*d from dvd_mul_left ..).trans (apAt_dvd_sub hq wq hz)) align
  have both {z : ℤ} (dvd : d∣z-t) (low : max l i≤z) (high : z≤min r j) : z∈P ∧ z∈R := by
    constructor
    · exact apAt_fill hp hl hr' (by omega) (by omega)
        (by rw [show z-l=z-t+(t-l) by ring]; exact dvd_add dvd (apAt_dvd_sub hp hl tp))
    · exact apAt_fill hr hi hj (by omega) (by omega)
        (by rw [show z-i=z-t+(t-i) by ring]; exact dvd_add dvd (apAt_dvd_sub hr hi tr))
  have pt := ep _ tp
  have rt := er _ tr
  obtain ⟨pa,ra⟩ := both (z:=max l i) (by
    rcases le_total l i with e|e
    · rw [max_eq_right e]; exact apAt_dvd_sub hr tr hi
    rw [max_eq_left e]; exact apAt_dvd_sub hp tp hl) le_rfl (by omega)
  obtain ⟨pb,rb⟩ := both (z:=min r j) (by
    rcases le_total r j with e|e
    · rw [min_eq_left e]; exact apAt_dvd_sub hp tp hr'
    rw [min_eq_right e]; exact apAt_dvd_sub hr tr hj) (by omega) le_rfl
  have g := gap hp hr dvd_rfl pair pa ra pb rb
  have p := width hp hl hr' ep lp
  have s := width hr hi hj er lr
  have q := width hq hu hv eq lq
  have a := narrow hp hq hl hr' hu hv
    (by rw [show u-l=u-t+(t-l) by ring];exact dvd_add (points _ hu) (apAt_dvd_sub hp hl tp)) p q pos pq
  have b := narrow hr hq hi hj hu hv
    (by rw [show u-i=u-t+(t-i) by ring];exact dvd_add (points _ hu) (apAt_dvd_sub hr hi tr)) s q pos rq
  suffices r < u ∨ v < l ∨ j < u ∨ v < i by
    rcases this with e|e|e|e
    · exact Or.inl (Or.inl fun x hx y hy => lt_of_le_of_lt (ep x hx).2 (e.trans_le (eq y hy).1))
    · exact Or.inl (Or.inr fun x hx y hy => lt_of_le_of_lt (eq x hx).2 (e.trans_le (ep y hy).1))
    · exact Or.inr (Or.inl fun x hx y hy => lt_of_le_of_lt (er x hx).2 (e.trans_le (eq y hy).1))
    · exact Or.inr (Or.inr fun x hx y hy => lt_of_le_of_lt (eq x hx).2 (e.trans_le (er y hy).1))
  have pd := hp.1
  have pk := mul_nonneg pd.le (Int.natCast_nonneg k)
  have ae : d*(3*(k:ℤ)+2)=3*(d*k)+2*d := by ring
  have be : 2*d*(3*(k:ℤ)+2)=6*(d*k)+4*d := by ring
  have ce : 2*d*((k:ℤ)+1)=2*(d*k)+2*d := by ring
  rw [ae] at p s
  rw [be] at q
  rw [ce] at a b
  omega

def order (n : ℕ) (d x : ℤ) := x%d*n+x

/-- For a repeated mark at step d and another at step 2d, one of
the d-cores lies entirely to one side of the doubled core. -/
theorem separate {n : ℕ} (hp : APAt d t P) (hr : APAt d t R) (hq : APAt (2*d) w Q)
    (tp : t∈P) (tr : t∈R) (wq : w∈Q) (pos : 0<k)
    (lp : 3*k+3≤P.card) (lr : 3*k+3≤R.card) (lq : 3*k+3≤Q.card)
    (pair : (P∩R).card≤k+1) (pq : (P∩Q).card≤k+1) (rq : (R∩Q).card≤k+1)
    (sp : P⊆Ground n) (sq : Q⊆Ground n) :
    Apart (order n d) P Q ∨ Apart (order n d) R Q := by
  have eqp {A : Finset ℤ} (h : APAt d t A) (ht : t∈A) (i : ℤ) (hi : i∈A) :
      order n d i=t%d*n+i := by
    unfold order
    rw [show i%d=t%d from Int.modEq_iff_dvd.mpr (apAt_dvd_sub h hi ht)]
  have eqq (j : ℤ) (hj : j∈Q) : order n d j=w%d*n+j := by
    unfold order
    rw [show j%d=w%d from Int.modEq_iff_dvd.mpr
      ((show d∣2*d from dvd_mul_left ..).trans (apAt_dvd_sub hq hj wq))]
  rcases lt_trichotomy (t%d) (w%d) with a|a|a
  · left; left
    intro i hi j hj
    rw [eqp hp tp i hi,eqq j hj]
    have z := mul_le_mul_of_nonneg_right (show t%d+1≤w%d by omega) (Int.natCast_nonneg n)
    rw [add_mul,one_mul] at z
    have := (mem_ground n _).mp (sp hi)
    have := (mem_ground n _).mp (sq hj)
    omega
  · have lift {A : Finset ℤ} (h : APAt d t A) (ht : t∈A) :
        Apart id A Q → Apart (order n d) A Q := by
      rintro (i|i)
      · left; intro u hu v hv
        rw [eqp h ht u hu,eqq v hv,a]
        exact add_lt_add_right (i u hu v hv) _
      right; intro u hu v hv
      rw [eqq u hu,eqp h ht v hv,a]
      exact add_lt_add_right (i u hu v hv) _
    exact (same hp hr hq tp tr wq (Int.modEq_iff_dvd.mp a) pos lp lr lq pair pq rq).imp
      (lift hp tp) (lift hr tr)
  · left; right
    intro j hj i hi
    rw [eqp hp tp i hi,eqq j hj]
    have z := mul_le_mul_of_nonneg_right (show w%d+1≤t%d by omega) (Int.natCast_nonneg n)
    rw [add_mul,one_mul] at z
    have := (mem_ground n _).mp (sp hi)
    have := (mem_ground n _).mp (sq hj)
    omega

end JSP233.GradeTwice
