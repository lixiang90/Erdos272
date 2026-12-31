module

public import Erdos272.Counting.N750.SpanJoint

@[expose] public section
namespace JSP233.GradeSolo
open StarCompletion APGeometry APCount41
open scoped Classical BigOperators
set_option autoImplicit false

variable {G : Finset ℤ} {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
  {f : ℤ → ℤ} {x y : ℤ} {S T U V : Finset ℤ}

/-- The residue classes are placed end to end. Only the interval
property and separation of the points of the ground set will matter. -/
structure Lines (G : Finset ℤ) (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ)
    (f : ℤ → ℤ) : Prop where
  inj : ∀ x∈G,∀ y∈G,f x=f y → x=y
  fill : ∀ S∈A,∀ x∈P S,∀ y∈G,∀ z∈P S,f x≤f y → f y≤f z → y∈P S

theorem lines {n d : ℕ} (sub : ∀ S∈A,P S⊆Ground n)
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) :
    ∃ f,Lines (Ground n) A P f := by
  let f := fun x : ℤ => x%d*(n:ℤ)+x
  have mono (x) (hx : x∈Ground n) (y) (hy : y∈Ground n) (h : f x≤f y) :
      x%(d:ℤ)≤y%d := by
    by_contra! gt
    have e := mul_le_mul_of_nonneg_right (show y%(d:ℤ)+1≤x%d by omega) (Int.natCast_nonneg n)
    rw [add_mul,one_mul] at e
    have := (mem_ground n _).mp hx
    have := (mem_ground n _).mp hy
    unfold f at h
    omega
  refine ⟨f,?_,?_⟩
  · intro x hx y hy h
    have e := le_antisymm (mono x hx y hy h.le) (mono y hy x hx h.ge)
    unfold f at h
    rw [e] at h
    omega
  intro S hs x hx y hy z hz l r
  obtain ⟨p,ap⟩ := step S hs
  have eq : x%(d:ℤ)=z%d := Int.modEq_iff_dvd.mpr (apAt_dvd_sub ap hx hz)
  have e := mono x (sub S hs hx) y hy l
  have g := mono y hy z (sub S hs hz) r
  have mid := le_antisymm e (g.trans_eq eq.symm)
  unfold f at l r
  rw [←mid] at l r
  rw [←eq] at r
  exact apAt_fill ap hx hz (by omega) (by omega) (Int.modEq_iff_dvd.mp mid)

structure System (G : Finset ℤ) (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) : Prop where
  sub : ∀ S∈A,P S⊆G
  ne : ∀ S∈A,(P S).Nonempty
  meet : ∀ S∈A,∀ T∈A,(S∩T).Nonempty
  only : ∀ S∈A,(S\P S).card≤1
  cap : ∀ S∈A,∀ T∈A,∀ x∈S\P S,x∈P T → (P S∩P T).card≤2

def marked (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) (x : ℤ) :=
  A.filter fun S => x∈S\P S

private def before (f : ℤ → ℤ) (I J : Finset ℤ) :=
  ∀ i∈I,∀ j∈J,f i<f j

private theorem separate (b : System G A P) (l : Lines G A P f) (s : S∈A) (t : T∈A)
    (dis : ¬(P S∩P T).Nonempty) : before f (P S) (P T) ∨ before f (P T) (P S) := by
  obtain ⟨i,hi,ls⟩ := Finset.exists_min_image _ f (b.ne S s)
  obtain ⟨j,hj,lt⟩ := Finset.exists_min_image _ f (b.ne T t)
  rcases le_total (f i) (f j) with h|h
  · left
    intro x hx y hy
    by_contra! e
    exact dis ⟨_,Finset.mem_inter.mpr
      ⟨l.fill S s i hi y (b.sub T t hy) x hx (h.trans (lt y hy)) e,hy⟩⟩
  right
  intro x hx y hy
  by_contra! e
  exact dis ⟨_,Finset.mem_inter.mpr
    ⟨hy,l.fill T t j hj y (b.sub S s hy) x hx (h.trans (ls y hy)) e⟩⟩

private theorem cross (b : System G A P) (l : Lines G A P f)
    (s : S∈A) (t : T∈A) (u : U∈A) (v : V∈A)
    (a : ¬(P S∩P T).Nonempty) (c : ¬(P U∩P V).Nonempty)
    (su : (P S∩P U).Nonempty) (sv : (P S∩P V).Nonempty)
    (tu : (P T∩P U).Nonempty) (tv : (P T∩P V).Nonempty) : False := by
  have impossible {S T U V : Finset ℤ} (st : before f (P S) (P T)) (uv : before f (P U) (P V))
      (h : (P S∩P V).Nonempty) (k : (P T∩P U).Nonempty) : False := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    obtain ⟨si,vi⟩ := Finset.mem_inter.mp hi
    obtain ⟨tj,uj⟩ := Finset.mem_inter.mp hj
    exact lt_asymm (st i si j tj) (uv j uj i vi)
  rcases separate b l s t a with i|i <;> rcases separate b l u v c with j|j
  · exact impossible i j sv tu
  · exact impossible i j su tv
  · exact impossible i j tv su
  · exact impossible i j tu sv

private theorem meet_core (b : System G A P)
    (s : S∈marked A P x) (u : U∈marked A P y)
    (ne : x≠y) (nx : x∉P U) (ny : y∉P S) : (P S∩P U).Nonempty := by
  obtain ⟨s,hx⟩ := Finset.mem_filter.mp s
  obtain ⟨u,hy⟩ := Finset.mem_filter.mp u
  obtain ⟨z,hz⟩ := b.meet S s U u
  obtain ⟨zs,zu⟩ := Finset.mem_inter.mp hz
  have i : z∉P S → z=x := fun h =>
    Finset.card_le_one.mp (b.only S s) _ (Finset.mem_sdiff.mpr ⟨zs,h⟩) _ hx
  have j : z∉P U → z=y := fun h =>
    Finset.card_le_one.mp (b.only U u) _ (Finset.mem_sdiff.mpr ⟨zu,h⟩) _ hy
  refine ⟨z,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
  · by_contra h
    exact ne ((i h).symm.trans (j (by rwa [i h])))
  · by_contra h
    exact ne ((i (by rwa [j h])).symm.trans (j h))

private def left (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) (f : ℤ → ℤ) (x : ℤ) :=
  ∃ S∈marked A P x,∃ T∈marked A P x,(∀ i∈P S,f x<f i) ∧ before f (P S) (P T)

private theorem forces (b : System G A P) (l : Lines G A P f) (s : S∈marked A P x)
    (t : T∈marked A P x) (st : before f (P S) (P T)) (h : f x<f y)
    (hy : left A P f y) : y∈P S := by
  obtain ⟨U,u,V,v,low,uv⟩ := hy
  have mi {R : Finset ℤ} (hr : R∈marked A P x) (ny : y∉P R)
      {W : Finset ℤ} (hw : W∈marked A P y) (lo : ∀ i∈P W,f y<f i) : (P R∩P W).Nonempty :=
    meet_core b hr hw (fun e => by rw [e] at h; omega) (fun e => lt_asymm h (lo _ e)) ny
  have sa := (Finset.mem_filter.mp s).1
  have ta := (Finset.mem_filter.mp t).1
  have ua := (Finset.mem_filter.mp u).1
  have va := (Finset.mem_filter.mp v).1
  obtain ⟨i,hi⟩ := b.ne U ua
  have high : ∀ j∈P V,f y<f j := fun j hj => (low i hi).trans (uv _ hi _ hj)
  by_contra no
  have su := mi s no u low
  have nt : y∉P T := by
    obtain ⟨j,hj⟩ := su
    obtain ⟨r,z⟩ := Finset.mem_inter.mp hj
    exact fun e => lt_asymm (st _ r _ e) (low j z)
  have dis {I J : Finset ℤ} (h : before f I J) : ¬(I∩J).Nonempty := by
    rintro ⟨i,hi⟩
    obtain ⟨a,c⟩ := Finset.mem_inter.mp hi
    exact lt_irrefl _ (h _ a _ c)
  exact cross b l sa ta ua va (dis st) (dis uv) su (mi s no v high) (mi t nt u low) (mi t nt v high)

private theorem four (b : System G A P) (l : Lines G A P f) :
    (G.filter (left A P f)).card≤4 := by
  let L := G.filter (left A P f)
  have take {R : Finset ℤ} (sub : R⊆L) (ne : R.Nonempty) :
      ∃ x∈R,∃ S∈marked A P x,R.erase x⊆P S := by
    obtain ⟨x,hx,least⟩ := Finset.exists_min_image _ f ne
    obtain ⟨gx,S,s,T,t,_,st⟩ := Finset.mem_filter.mp (sub hx)
    refine ⟨x,hx,S,s,?_⟩
    intro y hy
    obtain ⟨neq,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨gy,i⟩ := Finset.mem_filter.mp (sub hy)
    exact forces b l s t st ((least y hy).lt_of_ne (fun e => neq (l.inj _ gx _ gy e).symm)) i
  change L.card≤4
  rcases L.eq_empty_or_nonempty with e|g
  · simp [e]
  obtain ⟨x,hx,S,s,inc⟩ := take (Finset.Subset.refl L) g
  have c := Finset.card_erase_add_one hx
  rcases (L.erase x).eq_empty_or_nonempty with e|g
  · rw [e,Finset.card_empty] at c; omega
  obtain ⟨y,hy,T,t,j⟩ := take (Finset.erase_subset ..) g
  obtain ⟨ta,mark⟩ := Finset.mem_filter.mp t
  have cap := b.cap T ta S (Finset.mem_filter.mp s).1 y mark (inc hy)
  have u := (Finset.card_le_card (Finset.subset_inter j ((Finset.erase_subset ..).trans inc))).trans cap
  have := Finset.card_erase_add_one hy
  omega

private def middle (A : Finset (Finset ℤ)) (f : ℤ → ℤ) (x : ℤ) :=
  (∃ S∈A,∀ i∈S,f i≤f x) ∧ (∃ T∈A,∀ i∈T,f x≤f i)

private theorem classify (b : System G A P) (l : Lines G A P f) (gx : x∈G)
    (s : S∈marked A P x) (t : T∈marked A P x) (st : before f (P S) (P T)) :
    left A P f x ∨ left A P (fun i => -f i) x ∨ middle A f x := by
  by_cases h : ∀ i∈P S,f x<f i
  · exact Or.inl ⟨S,s,T,t,h,st⟩
  by_cases j : ∀ i∈P T,f i<f x
  · exact Or.inr (Or.inl ⟨T,t,S,s,fun i hi => neg_lt_neg (j i hi),fun i hi k hk =>
      neg_lt_neg (st k hk i hi)⟩)
  obtain ⟨sa,sx⟩ := Finset.mem_filter.mp s
  obtain ⟨ta,tx⟩ := Finset.mem_filter.mp t
  push Not at h j
  obtain ⟨i,hi,il⟩ := h
  obtain ⟨k,hk,kr⟩ := j
  refine Or.inr (Or.inr ⟨⟨S,sa,?_⟩,⟨T,ta,?_⟩⟩)
  · intro z hz
    by_cases m : z∈P S
    · exact le_of_not_gt (fun p => (Finset.mem_sdiff.mp sx).2 (l.fill S sa i hi _ gx z m il p.le))
    rw [Finset.card_le_one.mp (b.only S sa) _ (Finset.mem_sdiff.mpr ⟨hz,m⟩) _ sx]
  · intro z hz
    by_cases m : z∈P T
    · exact le_of_not_gt (fun p => (Finset.mem_sdiff.mp tx).2 (l.fill T ta z m _ gx k hk p.le kr))
    rw [Finset.card_le_one.mp (b.only T ta) _ (Finset.mem_sdiff.mpr ⟨hz,m⟩) _ tx]

def exception (A : Finset (Finset ℤ)) (P : Finset ℤ → Finset ℤ) (x : ℤ) :=
  ∃ S∈marked A P x,∃ T∈marked A P x,¬(P S∩P T).Nonempty

/-- All residues together have at most nine exceptional marks. -/
theorem nine (b : System G A P) (l : Lines G A P f) :
    (G.filter (exception A P)).card≤9 := by
  let g := fun i => -f i
  have rev : Lines G A P g := by
    refine ⟨fun i hi j hj e => l.inj i hi j hj (neg_injective e),?_⟩
    intro S s i hi j hj k hk h t
    exact l.fill S s k hk _ hj i hi (neg_le_neg_iff.mp t) (neg_le_neg_iff.mp h)
  have mid : (G.filter (middle A f)).card≤1 := by
    have le {x y} (hx : middle A f x) (hy : middle A f y) : f y≤f x := by
      obtain ⟨S,s,p⟩ := hx.1
      obtain ⟨T,t,q⟩ := hy.2
      obtain ⟨i,hi⟩ := b.meet S s T t
      obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hi
      exact (q i ht).trans (p i hs)
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨gx,mx⟩ := Finset.mem_filter.mp hx
    obtain ⟨gy,my⟩ := Finset.mem_filter.mp hy
    exact l.inj _ gx _ gy (le_antisymm (le my mx) (le mx my))
  apply (Finset.card_le_card ?_).trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add (four b l) ((Finset.card_union_le ..).trans
      (Nat.add_le_add (four b rev) mid))).trans (by decide)))
  intro x hx
  obtain ⟨gx,S,s,T,t,h⟩ := Finset.mem_filter.mp hx
  simp only [Finset.mem_union,Finset.mem_filter,gx,true_and]
  rcases separate b l (Finset.mem_filter.mp s).1 (Finset.mem_filter.mp t).1 h with st|ts
  · exact classify b l gx s t st
  exact classify b l gx t s ts

/-- A fibre exceeding the price of one pivot has disjoint cores.
Use the same argument after excluding the cores through another mark. -/
private theorem split_pair {B : Finset (Finset ℤ)}
    (b : System G A P) (l : Lines G A P f) (sub : B⊆A)
    (no : ∀ t,¬∀ S∈B,t∈P S) : ∃ S∈B,∃ T∈B,¬(P S∩P T).Nonempty := by
  by_contra! meet
  rcases B.eq_empty_or_nonempty with e|h
  · exact no 0 (by simp [e])
  have ends (S) (s : S∈B) := Finset.exists_max_image _ f (b.ne S (sub s))
  choose z hz last using ends
  obtain ⟨S,s,least⟩ := Finset.exists_min_image B (fun T => if t : T∈B then f (z T t) else 0) h
  apply no (z S s)
  intro T t
  obtain ⟨y,hy⟩ := meet S s T t
  obtain ⟨ys,yt⟩ := Finset.mem_inter.mp hy
  have e := least T t
  simp only [dite_eq_left s,dite_eq_left t] at e
  exact l.fill T (sub t) y yt _ (b.sub S (sub s) (hz S s)) _ (hz T t) (last S s y ys) e

/-- At most one mark can exceed the price of two pivot points. This
and the nine exceptional marks give a constant additive error per stride. -/
theorem count (b : System G A P) (l : Lines G A P f) {m o : ℕ} (w : ℤ → ℕ)
    (outer : ∀ x,(marked A P x).card≤m*o)
    (point : ∀ x∈G,∀ B⊆marked A P x,∀ t : ℤ,(∀ S∈B,t∈P S) → B.card+w x≤o) :
    (∑ x∈G,((marked A P x).card+w x))≤G.card*o+(m+8)*o := by
  let val := fun x => (marked A P x).card+w x
  let high := fun x => 2*o<val x
  have two (x) (hx : x∈G) (big : high x) (y : ℤ) :
      ∃ S∈marked A P x,∃ T∈marked A P x, y∉P S ∧ y∉P T ∧ ¬(P S∩P T).Nonempty := by
    let B := marked A P x
    have bound := point x hx _ (Finset.filter_subset (fun S => y∈P S) B) y
      (fun _ hs => (Finset.mem_filter.mp hs).2)
    have e := Finset.card_filter_add_card_filter_not (s:=B) (fun S => y∈P S)
    obtain ⟨S,s,T,t,h⟩ := split_pair b l
      ((Finset.filter_subset (fun S => y∉P S) B).trans (Finset.filter_subset _ _)) (by
        intro z all
        have cost := point x hx _ (Finset.filter_subset _ B) z all
        change 2*o<B.card+w x at big
        omega)
    obtain ⟨s,i⟩ := Finset.mem_filter.mp s
    obtain ⟨t,j⟩ := Finset.mem_filter.mp t
    exact ⟨S,s,T,t,i,j,h⟩
  have one : (G.filter high).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨gx,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨gy,py⟩ := Finset.mem_filter.mp hy
    obtain ⟨S,s,T,t,sy,ty,a⟩ := two x gx px y
    obtain ⟨U,u,V,v,ux,vx,c⟩ := two y gy py x
    exact cross b l (Finset.mem_filter.mp s).1 (Finset.mem_filter.mp t).1
      (Finset.mem_filter.mp u).1 (Finset.mem_filter.mp v).1 a c
      (meet_core b s u ne ux sy) (meet_core b s v ne vx sy)
      (meet_core b t u ne ux ty) (meet_core b t v ne vx ty)
  have term (x) (gx : x∈G) : val x≤o+(if exception A P x then o else 0)+
      (if high x then m*o-o else 0) := by
    by_cases ex : exception A P x
    · rw [ite_eq_left ex]
      split
      · have h := point x gx ∅ (Finset.empty_subset _) 0 (by simp)
        simp only [Finset.card_empty] at h
        have := outer x
        unfold val
        omega
      · next h => unfold high at h; omega
    have small : val x≤o := by
      by_contra! p
      exact ex (split_pair (B:=marked A P x) b l (Finset.filter_subset _ A) (fun t a =>
        (point x gx _ (Finset.Subset.refl _) t a).not_gt p))
    omega
  have z := Finset.sum_le_sum term
  conv_rhs at z => rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  simp only [Finset.sum_const,smul_eq_mul] at z
  have e := Nat.mul_le_mul_right o (nine b l)
  have h := Nat.mul_le_mul_right (m*o-o) one
  rw [Nat.add_mul]
  by_cases u : m*o≥o
  · exact z.trans ((Nat.add_le_add (Nat.add_le_add (le_refl (G.card*o)) e) h).trans (by omega))
  have m0 : m=0 := by
    by_contra! v
    exact u (by simpa using Nat.mul_le_mul_right o (show 1≤m by omega))
  have small (x) (gx : x∈G) : val x≤o := by
    have t := outer x
    rw [m0,zero_mul] at t
    have w0 := point x gx ∅ (Finset.empty_subset _) 0 (by simp)
    unfold val
    omega
  simpa [smul_eq_mul] using (Finset.sum_le_sum small).trans (Nat.le_add_right _ (m*o+8*o))

end JSP233.GradeSolo
