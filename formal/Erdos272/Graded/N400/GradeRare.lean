module

public import Erdos272.Graded.N400.GradeQuarter

@[expose] public section
namespace JSP233.GradeRare
open StarCompletion APGeometry APCount41 SourceBridge208 FarCapacity112 IntrinsicTriples208
open PureSource208 CoreUnionSource200000 MixedCore200000 PairPool200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem triangle {s e : ℕ} (cap : s≤698) (len : e+18≤s) :
    2*e*(e+1)≤physicalK s e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have prev := ih (by omega)
    have h := LowResourceBridges3040.finite_totient_ratio (N:=s) (m:=s-(e+1))
      (by omega) (Nat.sub_le _ _)
    have prod := Nat.mul_le_mul (show 4≤Nat.totient (s-(e+1)) by omega)
      (DensePool158375.multiplicity_first_step (s:=s) (e:=e+1) (by omega) (by omega))
    rw [physicalK_succ (by omega : e<s)]
    nlinarith only [prev,prod]

/-- Two or more outside points already pay the quadratic price.
The bulk case uses just four totatives per denominator. -/
theorem multiple {S : Finset ℤ} (cap : S.card≤698) (lo : 36≤S.card)
    (two : 2≤Defect S) : (S.card-4)^2≤2*(Pool S).card := by
  let e := Defect S
  let a := MaxAPSize S
  have split : a+e=S.card := by
    have := maxAPSize_le_card S
    unfold a e Defect; omega
  by_cases high : S.card/2≤e
  · have p := (triangle (e:=S.card/2) cap (by omega)).trans (actual_source_of_defect (by omega) high)
    have m := Nat.pow_le_pow_left (show S.card-4≤2*(S.card/2) by omega) 2
    nlinarith only [p,m,Nat.zero_le (S.card/2)]
  have pay {k : ℕ} (ke : k≤e) :
      (k:ℝ)*((2715/10000)*(a:ℝ)^2-3/2*a)≤(Pool S).card := by
    refine (mul_le_mul_of_nonneg_left (DescentAvoiders.unit a) (Nat.cast_nonneg k)).trans ?_
    exact_mod_cast (Nat.mul_le_mul_right _ ke).trans (actual_union_core_source (S:=S) (by omega))
  suffices h : ((S.card:ℝ)-4)^2≤2*(Pool S).card by
    exact_mod_cast (show ((S.card-4:ℕ):ℝ)^2≤2*(Pool S).card by
      rw [Nat.cast_sub (by omega : 4≤S.card),Nat.cast_ofNat]; exact h)
  have one : (36:ℝ)≤S.card := by exact_mod_cast lo
  have step {u v : ℕ} (le : S.card≤u*a+v) :
      ((S.card:ℝ)-4)^2 ≤ (u*(a:ℝ)+v-4)^2 :=
    pow_le_pow_left₀ (by linarith only [one]) (sub_le_sub (by exact_mod_cast le) le_rfl) _
  by_cases edge : e=2
  · have p := pay (show 2≤e from two)
    have z := step (u:=1) (v:=2) (by omega)
    have al : (34:ℝ)≤a := by exact_mod_cast (show 34≤a by omega)
    norm_num at p z
    linarith only [p,z,al,sq_nonneg ((a:ℝ)-34)]
  by_cases short : e≤4
  · have k : 3≤e := by change 2≤e at two; omega
    have p := pay k
    have z := step (u:=1) (v:=4) (by omega)
    have al : (32:ℝ)≤a := by exact_mod_cast (show 32≤a by omega)
    norm_num at p z
    linarith only [p,z,al,sq_nonneg ((a:ℝ)-32)]
  by_cases mid : e≤11
  · have k : 5≤e := by omega
    have p := pay k
    have z := step (u:=1) (v:=11) (by omega)
    have al : (25:ℝ)≤a := by exact_mod_cast (show 25≤a by omega)
    norm_num at p z
    linarith only [p,z,al,sq_nonneg ((a:ℝ)-25)]
  have k : 12≤e := by omega
  have p := pay k
  have z := step (u:=2) (v:=0) (by omega)
  have al : (18:ℝ)≤a := by exact_mod_cast (show 18≤a by omega)
  norm_num at p z
  linarith only [p,z,al,sq_nonneg ((a:ℝ)-18)]

variable {n d s : ℕ} {x : ℤ} {P S : Finset ℤ}

private def triple (z b : ℤ) : Finset ℤ := {z,z+b,z+b+b}

private theorem three {z b : ℤ} (h : b≠0) : (triple z b).card=3 := by
  simp [triple,show z≠z+b by omega,show z≠z+b+b by omega,show z+b≠z+b+b by omega]

private theorem direction {p : ℤ} (ap : APAt (d:ℤ) p P) (inc : P⊆S)
    (len : s-1≤P.card) (big : 36≤s) (one : (S\P).card=1) (hx : x∈S\P)
    (low : 2*(Pool S).card<(s-4)^2) (phase : ∀ u∈S,∀ v∈S,(d:ℤ)∣v-u) :
    ((∀ y∈P,x<y) ∧ triple (x+d*(radius s:ℤ)) d⊆P) ∨
    ((∀ y∈P,y<x) ∧ triple (x-d*(radius s:ℤ)) (-(d:ℤ))⊆P) := by
  obtain ⟨y,hy,a,b⟩ := near ap inc len big one hx low (fun t h => phase x (Finset.mem_sdiff.mp hx).1 t (inc h))
  obtain ⟨xs,out⟩ := Finset.mem_sdiff.mp hx
  have ne : P.Nonempty := ⟨y,hy⟩
  have lm := P.min'_mem ne
  have rm := P.max'_mem ne
  have le := P.min'_le y hy
  have ge := P.le_max' y hy
  have pos := ap.1
  have base := phase _ (inc lm) x xs
  have span : (d:ℤ)*(radius s:ℤ)+d≤P.max' ne-P.min' ne := by
    rw [apAt_span_eq ap ne,←mul_add_one]
    exact mul_le_mul_of_nonneg_left (by unfold radius; omega) pos.le
  have mem (t : ℤ) (l : P.min' ne≤t) (r : t≤P.max' ne) (dv : (d:ℤ)∣t-x) : t∈P :=
    apAt_fill ap lm rm l r (by simpa using dvd_add dv base)
  have dv (z : ℤ) : (d:ℤ)∣x+d*z-x := by simp
  have move (t : ℤ) (a : (d:ℤ)∣t-x) (b : ℤ) (bb : (d:ℤ)∣b) : (d:ℤ)∣t+b-x := by
    rw [show t+b-x=t-x+b by omega]
    exact dvd_add a bb
  by_cases left : x<P.min' ne
  · have h := Int.le_of_dvd (by omega : 0<P.min' ne-x) (phase x xs _ (inc lm))
    refine .inl ⟨fun z hz => left.trans_le (P.min'_le z hz),?_⟩
    simp only [triple,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    refine ⟨mem _ (by omega) (by omega) ?_,mem _ (by omega) (by omega) ?_,mem _ (by omega) (by omega) ?_⟩
    · apply dv
    · exact move _ (dv _) _ (dvd_refl _)
    · exact move _ (move _ (dv _) _ (dvd_refl _)) _ (dvd_refl _)
  have right : P.max' ne<x := by
    by_contra! q
    exact out (apAt_fill ap lm rm (by omega) q base)
  have h := Int.le_of_dvd (by omega : 0<x-P.max' ne) (phase _ (inc rm) x xs)
  refine .inr ⟨fun z hz => (P.le_max' z hz).trans_lt right,?_⟩
  simp only [triple,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  refine ⟨mem _ (by omega) (by omega) ?_,mem _ (by omega) (by omega) ?_,mem _ (by omega) (by omega) ?_⟩
  all_goals rw [show x-(d:ℤ)*(radius s:ℤ)=x+d*(-(radius s:ℤ)) by ring]
  · apply dv
  · exact move _ (dv _) _ (by simp)
  · exact move _ (move _ (dv _) _ (by simp)) _ (by simp)

open GradeSolo
open CosetWindow (line line_card)

def price (s w : ℕ) := min (w+9) (2*(w-(s-1)))
def tight (s w : ℕ) := min (price s w) (4*radius s+4)

/-- Count from both ends and retain only the two short ranges
of marks that can intersect an extremal member. -/
private theorem row {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ}
    (legal : Legal (Ground n) A) (core : ∀ S∈A,MaximumAPCore S (P S))
    (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S)) (large : ∀ S∈A,s-1≤(P S).card)
    (one : ∀ S∈A,(S\P S).card=1) (phase : ∀ S∈A,∀ x∈S,∀ y∈S,(d:ℤ)∣y-x)
    (big : 36≤s) (poor : ∀ S∈A,2*(Pool S).card<(s-4)^2) :
    A.card≤tight s ((n-1)/d+1) := by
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
  have subP (S) (h : S∈A) := (core S h).1.trans (subQ S h)
  have cap (S) (hs : S∈A) (T) (ht : T∈A) (neq : S≠T) (x) (hx : x∈S\P S) (hit : x∈T) :
      (P S∩P T).card≤2 := by
    rcases (P S∩P T).eq_empty_or_nonempty with e|⟨y,hy⟩
    · simp [e]
    obtain ⟨_,first⟩ := step S hs
    obtain ⟨_,second⟩ := step T ht
    have k := MarkedCoreEnds20258.marked_overlap legal hs ht neq
      (maximum_core_is_maximal (core S hs)) (core T ht).1
      (apAt_rebase first (Finset.mem_inter.mp hy).1) (apAt_rebase second (Finset.mem_inter.mp hy).2)
      hx hit (one S hs).le (by decide : 2≤2) (fun _ => StepClass208.ratio_two)
      (fun U ap i => (core S hs).2.2 U i ap)
    norm_num at k
    omega

  let D := fun (f : ℤ → ℤ) (x : ℤ) => (marked A P x).filter fun S => ∀ y∈P S,f x<f y
  let B := fun f => Q.filter fun x => (D f x).Nonempty
  let neg := fun i : ℤ => -i
  have endpoint (g : ℤ → ℤ) : (B g).card≤w-(s-1) := by
    rcases (B g).eq_empty_or_nonempty with e|nb
    · simp [e]
    obtain ⟨x,hx,last⟩ := Finset.exists_max_image (B g) g nb
    obtain ⟨S,h⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨m,after⟩ := Finset.mem_filter.mp h
    have sa := (Finset.mem_filter.mp m).1
    have sep : Disjoint (B g) (P S) := Finset.disjoint_left.mpr fun y hy u => (after y u).not_ge (last y hy)
    have k := (Finset.card_le_card (Finset.union_subset (show B g⊆Q from Finset.filter_subset _ _)
      (subP S sa))).trans size
    rw [Finset.card_union_of_disjoint sep] at k
    have := large S sa
    omega
  -- At the first mark only two short end segments can contain marks
  -- pointing in the same direction. In the middle, three consecutive
  -- points of the later core would be shared together with its mark.
  have crowded (g : ℤ → ℤ) (orient : g=id ∨ g=neg) : (B g).card≤2*radius s+2 := by
    rcases (B g).eq_empty_or_nonempty with e|nb
    · simp [e]
    obtain ⟨x,hx,first⟩ := Finset.exists_min_image (B g) g nb
    obtain ⟨qx,S,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨m,after⟩ := Finset.mem_filter.mp h
    obtain ⟨hs,mark⟩ := Finset.mem_filter.mp m
    obtain ⟨p,ap⟩ := step S hs
    obtain ⟨r,hr,last⟩ := Finset.exists_max_image (P S) g (ne S hs)
    have pos := ap.1
    let span := (d:ℤ)*(radius s:ℤ)
    obtain ⟨a,ha,left,right⟩ := near ap (core S hs).1 (large S hs) big (one S hs) mark (poor S hs)
      (fun t h => phase S hs x (Finset.mem_sdiff.mp mark).1 t ((core S hs).1 h))
    have bound : g a≤g x+span := by
      rcases orient with rfl|rfl <;> simp only [id,neg,span] <;> omega
    have congr {u v} (hu : u∈Q) (hv : v∈Q) : (d:ℤ)∣u-v := by
      rw [show u-v=(u-z)-(v-z) by omega]
      exact dvd_sub (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    have reach {u} (hu : u∈Q) (low : g x+span≤g u) (high : g u≤g r) : u∈P S := by
      have v := congr hu (subP S hs ha)
      rcases orient with rfl|rfl
      · exact apAt_fill ap ha hr (bound.trans low) high v
      simp only [neg] at low high bound
      exact apAt_fill ap hr ha (by omega) (by omega) (congr hu (subP S hs hr))
    have moves {u v} (hu : u∈Q) (hv : v∈Q) : (d:ℤ)∣g u-g v := by
      rcases orient with rfl|rfl
      · exact congr hu hv
      simp only [neg]
      rw [show -u - -v=v-u by omega];exact congr hv hu
    let I := (Finset.range (radius s)).image (fun i : ℕ => g x + d*(i:ℤ))
    let J := (Finset.range (radius s+2)).image (fun i : ℕ => g r - d*(i:ℤ))
    have sub : (B g).image g ⊆ I∪J := by
      intro b hb
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨qy,T,ht⟩ := Finset.mem_filter.mp hy
      obtain ⟨u,dir⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht,yt⟩ := Finset.mem_filter.mp u
      have start := first y hy
      obtain ⟨w,hw⟩ := meet S hs T ht
      obtain ⟨ws,wt⟩ := Finset.mem_inter.mp hw
      have stop : g y≤g r := by
        have extremal (U) (i : U∈A) (v) (e : v∈U\P U) (inU : w∈U) : w=v ∨ w∈P U := by
          by_cases k : w∈P U
          · exact .inr k
          exact .inl (Finset.card_le_one.mp (one U i).le _ (Finset.mem_sdiff.mpr ⟨inU,k⟩) _ e)
        have gy : g y≤g w := by
          rcases extremal T ht y yt wt with rfl|k
          · exact le_rfl
          exact (dir w k).le
        apply gy.trans
        rcases extremal S hs x mark ws with e|k
        · rw [e]; exact (after r hr).le
        exact last w k
      by_cases low : g y<g x+span
      · obtain ⟨i,eqn⟩ := moves qy qx
        have i0 : 0 ≤ i := nonneg_of_mul_nonneg_right (by omega : 0≤(d:ℤ)*i) pos
        have tiny : i<(radius s:ℤ) := (mul_lt_mul_iff_of_pos_left pos).mp (by unfold span at low; omega)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i.toNat,Finset.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg i0]; omega⟩)
      have ys := reach qy (not_lt.mp low) stop
      have high : g r<g y+span+d+d := by
        by_contra! no
        have neST : T≠S := by rintro rfl; exact (Finset.mem_sdiff.mp yt).2 ys
        obtain ⟨_,aq⟩ := step T ht
        have mid := direction aq (core T ht).1 (large T ht) big (one T ht) yt (poor T ht) (phase T ht)
        have lim := cap T ht S hs neST y yt ((core S hs).1 ys)
        have clash (U : Finset ℤ) (a : U.card=3) (i : U⊆P T)
            (range : ∀ v∈U,g y≤g v ∧ g v≤g r) : False := by
          have ok : U⊆P S := fun v hv => reach (subP T ht (i hv))
            ((not_lt.mp low).trans (range v hv).1) (range v hv).2
          have := (Finset.card_le_card (Finset.subset_inter i ok)).trans lim
          omega
        obtain ⟨v,hv⟩ := ne T ht
        have ps : 0≤span := mul_nonneg pos.le (by omega)
        rcases orient with rfl|rfl
        · apply clash _ (three pos.ne') ((mid.resolve_right (fun e => (e.1 v hv).not_ge (dir v hv).le)).2)
          simp only [triple,Finset.mem_insert,Finset.mem_singleton,id]
          simp only [id,span] at no ps
          rintro _ (rfl|rfl|rfl) <;> omega
        apply clash _ (three (by omega : -(d:ℤ)≠0))
          ((mid.resolve_left (fun e => (e.1 v hv).not_ge (neg_lt_neg_iff.mp (dir v hv)).le)).2)
        simp only [triple,Finset.mem_insert,Finset.mem_singleton,neg]
        simp only [neg,span] at no ps
        rintro _ (rfl|rfl|rfl) <;> omega
      obtain ⟨i,eqn⟩ := moves (subP S hs hr) qy
      have i0 : 0 ≤ i := nonneg_of_mul_nonneg_right (by omega : 0≤(d:ℤ)*i) pos
      have tiny : i<(radius s:ℤ)+1+1 := (mul_lt_mul_iff_of_pos_left pos).mp (by
        rw [mul_add_one,mul_add_one]
        unfold span at high; omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i.toNat,Finset.mem_range.mpr (by omega),by rw [Int.toNat_of_nonneg i0]; omega⟩)
    have inj : Function.Injective g := by rcases orient with rfl|rfl; exact Function.injective_id; exact neg_injective
    have count := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    rw [Finset.card_image_of_injective _ inj] at count
    have il : I.card≤radius s := Finset.card_image_le.trans_eq (Finset.card_range _)
    have jl : J.card≤radius s+2 := Finset.card_image_le.trans_eq (Finset.card_range _)
    omega

  have count : A.card≤(B id).card+(B neg).card := by
    have raw := ResidualPool208.incidence_identity A Q (fun S => S\P S)
      (fun S hs => Finset.sdiff_subset.trans (subQ S hs))
    rw [Finset.sum_congr rfl one,Finset.sum_const,smul_eq_mul,mul_one] at raw
    have inds (g) : (B g).card=∑ x∈Q,if (D g x).Nonempty then 1 else 0 := by
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    rw [raw,inds,inds,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have part (S) (hs : S∈marked A P x) :
        ((∀ y∈P S,x<y) ∧ triple (x+d*(radius s:ℤ)) d⊆P S) ∨
        ((∀ y∈P S,y<x) ∧ triple (x-d*(radius s:ℤ)) (-(d:ℤ))⊆P S) := by
      obtain ⟨i,m⟩ := Finset.mem_filter.mp hs
      obtain ⟨_,ap⟩ := step S i
      exact direction ap (core S i).1 (large S i) big (one S i) m (poor S i) (phase S i)
    have pay (g : ℤ → ℤ) (U : Finset ℤ) (sz : U.card=3) (all : ∀ S∈D g x,U⊆P S) :
        (D g x).card ≤ if (D g x).Nonempty then 1 else 0 := by
      split
      swap
      · rename_i h; simp [Finset.not_nonempty_iff_eq_empty.mp h]
      apply Finset.card_le_one.mpr
      intro S h T t
      by_contra diff
      obtain ⟨sa,m⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
      obtain ⟨ta,k⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp t).1
      have lim := (Finset.card_le_card (Finset.subset_inter (all S h) (all T t))).trans
        (cap S sa T ta diff x m (Finset.mem_sdiff.mp k).1)
      omega
    have dp := (step R hr).choose_spec.1
    refine (Finset.card_le_card (show marked A P x⊆D id x∪D neg x from ?_)).trans ?_
    swap
    · apply (Finset.card_union_le ..).trans
      refine Nat.add_le_add (pay _ (triple (x+d*(radius s:ℤ)) d) (three (by omega)) ?_)
        (pay _ (triple (x-d*(radius s:ℤ)) (-(d:ℤ))) (three (by omega)) ?_)
      · intro S h
        obtain ⟨i,k⟩ := Finset.mem_filter.mp h
        obtain ⟨y,u⟩ := ne S (Finset.mem_filter.mp i).1
        exact ((part S i).resolve_right fun r => (r.1 y u).not_ge (k y u).le).2
      · intro S h
        obtain ⟨i,k⟩ := Finset.mem_filter.mp h
        obtain ⟨y,u⟩ := ne S (Finset.mem_filter.mp i).1
        exact ((part S i).resolve_left fun l => (l.1 y u).not_ge (neg_lt_neg_iff.mp (k y u)).le).2
    · intro S h
      rcases part S h with l|r
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,l.1⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,fun y u => neg_lt_neg (r.1 y u)⟩)

  have := endpoint id
  have := endpoint neg
  have := crowded id (.inl rfl)
  have := crowded neg (.inr rfl)
  unfold tight price
  unfold radius at *
  omega

open DoubleWindow (single)
open OffsetLine (special natural)

def accumulated (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => accumulated n a d+price a ((n-1)/(d+1)+1)

def budget (n l : ℕ) := accumulated n l ((n-1)/(l-2))

private theorem sum_eq (n a D : ℕ) :
    accumulated n a D=∑ d∈Finset.Icc 1 D,price a ((n-1)/d+1) := by
  induction D with
  | zero => simp [accumulated]
  | succ d ih => rw [accumulated,Finset.sum_Icc_succ_top (by omega),ih]

theorem budget_mono {l s : ℕ} (le : l≤s) (base : 36≤l) : budget n s≤budget n l := by
  rw [budget,budget,sum_eq,sum_eq]
  refine (Finset.sum_le_sum (s:=Finset.Icc 1 ((n-1)/(s-2)))
    (f:=fun d => price s ((n-1)/d+1)) (g:=fun d => price l ((n-1)/d+1)) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _))
  · intro d _
    unfold price
    omega
  · exact Finset.Icc_subset_Icc le_rfl (Nat.div_le_div_left (by omega) (by omega))

/-- Only single aligned marks in the two end segments can be cheap. -/
theorem population {n l : ℕ} {A : Finset (Finset ℤ)} (law : Legal (Ground n) A)
    (cap : n≤698) (lo : 36≤l) (bad : ∀ S∈A,¬IsAP S) (size : ∀ S∈A,l≤S.card)
    (poor : ∀ S∈A,2*(Pool S).card<(l-4)^2) : A.card≤∑ d∈Finset.Icc 1 ((n-1)/(l-2)),tight l ((n-1)/d+1) := by
  have low (S) (hs : S∈A) : special l S := by
    have sz := size S hs
    have p := poor S hs
    have one : Defect S=1 := by
      have := crooked_defect_positive (by omega : 2≤S.card) (bad S hs)
      by_contra no
      have t := Finset.card_le_card (law.1 S hs)
      rw [ground_card] at t
      have k := multiple (t.trans cap) (by omega) (by omega)
      exact p.not_ge ((Nat.pow_le_pow_left (Nat.sub_le_sub_right sz 4) 2).trans k)
    refine ⟨sz,one,?_⟩
    unfold Defect at one
    unfold natural
    have h := Nat.mul_le_mul (show l-4+1≤MaxAPSize S by omega) (show l-4≤MaxAPSize S-2 by omega)
    rw [Nat.add_mul,one_mul] at h
    rw [sq] at p
    omega
  classical
  let a := l-2
  have pos : 0<a := by omega
  have large (S) (hs : S∈A) : a+1≤MaxAPSize S := by
    obtain ⟨len,one,_⟩ := low S hs
    unfold Defect at one
    omega
  have legal : Legal (Ground n) A := ⟨fun S hs => law.1 S hs,fun S hs T ht => law.2 S hs T ht⟩
  obtain ⟨P,step,chosen⟩ := FarJoint112.exists_maximum_core_selection
    (F:=A) (fun S hs => Finset.card_pos.mp (by have := large S hs; have := maxAPSize_le_card S; omega))
  have card (S : Finset ℤ) (hs : S∈A) : (P S).card=MaxAPSize S := by
    have h := (chosen S hs).1
    exact le_antisymm (AP_card_le_max h.2.1 h.1) (Finset.sup_le (fun R hr =>
      h.2.2 R (Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2))
  have remnant (S : Finset ℤ) (hs : S∈A) : (S\P S).card=Defect S := by
    rw [Finset.card_sdiff_of_subset (chosen S hs).1.1,card S hs]; rfl
  have len (S : Finset ℤ) (hs : S∈A) : a+1≤(P S).card := by
    rw [card S hs]
    exact large S hs
  let D := Finset.Icc 1 ((n-1)/a)
  have maps (S : Finset ℤ) (hs : S∈A) : step S∈D := by
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have h := single (legal.1 S hs) (chosen S hs).1 (chosen S hs).2 (len S hs)
    have := ap.1
    exact Finset.mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le pos).mpr (by omega)⟩
  have one (S) (hs : S∈A) : (S\P S).card=1 := (remnant S hs).trans (low S hs).2.1
  have grid (S) (hs : S∈A) (i) (hi : i∈S) (j) (hj : j∈S) : (step S:ℤ)∣j-i := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (one S hs)
    have mark := (Finset.mem_sdiff.mp (show x∈S\P S by rw [hx];simp)).1
    obtain ⟨t,ht⟩ := isAP_nonempty (chosen S hs).1.2.1
    obtain ⟨p,ap⟩ := (chosen S hs).2
    have line (y) (hy : y∈P S) := apAt_dvd_sub ap ht hy
    have rest (y) (hy : y∈S) (diff : y≠x) : (step S:ℤ)∣y-t := by
      apply line
      by_contra miss
      exact diff (Finset.mem_singleton.mp (hx ▸ (Finset.mem_sdiff.mpr ⟨hy,miss⟩ : y∈S\P S) : y∈({x}:Finset ℤ)))
    have same : (step S:ℤ)∣x-t := by
      by_contra no
      have b := OffGridPool20258.actual_pool_bound (chosen S hs).1.1 mark line rest no
      have lt := (low S hs).2.2
      rw [←card S hs,natural] at lt
      rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one] at b
      rw [Nat.mul_sub,Nat.mul_two] at lt
      omega
    have all (y) (hy : y∈S) : (step S:ℤ)∣y-t := by
      by_cases e : y=x
      · rwa [e]
      exact rest y hy e
    simpa using dvd_sub (all j hj) (all i hi)

  rw [Finset.card_eq_sum_card_fiberwise (show Set.MapsTo step (A : Set _) (D : Set _) from maps)]
  apply Finset.sum_le_sum
  intro d hd
  let B := A.filter fun S => step S=d
  have sub : B⊆A := Finset.filter_subset _ _
  have legalB : Legal (Ground n) B := ⟨fun S h => law.1 S (sub h),fun S h T g => law.2 S (sub h) T (sub g)⟩
  apply row (d:=d) legalB (fun S h => (chosen S (sub h)).1) _ (fun S h => by
    have := len S (sub h)
    unfold a at this; omega) (fun S h => one S (sub h)) _ lo (fun S h => poor S (sub h))
  · intro S h
    rw [←(Finset.mem_filter.mp h).2]
    exact (chosen S (sub h)).2
  · intro S h
    rw [←(Finset.mem_filter.mp h).2]
    exact grid S (sub h)

/-- The seventh-span estimate allows four short ranges plus four
endpoint sites on each line. Sum their lengths before rounding. -/
def limit (n l : ℕ) := min (budget n l) (4*(n-1)/7+4*((n-1)/(l-2)))

theorem pay {l : ℕ} (le : l≤s) (big : 36≤l) :
    (∑ d∈Finset.Icc 1 ((n-1)/(s-2)),tight s ((n-1)/d+1))≤limit n l := by
  refine le_min ?_ ?_
  · have old := budget_mono (n:=n) le big
    rw [budget,sum_eq] at old
    exact (Finset.sum_le_sum (fun _ _ => min_le_left ..)).trans old
  let D := (n-1)/(s-2)
  have sub : D≤(n-1)/(l-2) := Nat.div_le_div_left (by omega) (by omega)
  apply le_trans (b:=∑ _d∈Finset.Icc 1 D,(4*radius s+4)) (Finset.sum_le_sum (fun _ _ => min_le_right ..))
  rw [Finset.sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_left_comm D,
    Nat.mul_comm D 4]
  have base : 7*radius s≤s-2 := Nat.mul_div_le _ _
  have lim := (Nat.mul_le_mul_left D base).trans (show D*(s-2)≤n-1 from Nat.div_mul_le_self _ _)
  rw [Nat.mul_left_comm] at lim
  omega

end
end JSP233.GradeRare
