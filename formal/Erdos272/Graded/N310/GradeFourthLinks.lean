module

public import Erdos272.Graded.N310.GradeFourthReach

@[expose] public section
namespace JSP233.GradeFourth
open StarCompletion APGeometry APCount41 SourceBridge208 EdgeWindow
open ChainTrace (Fault)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n g t h p q r : ℕ} {x y z : ℤ} {S T W : Finset ℤ} {A : Finset (Finset ℤ)}

abbrev Labels := Finset ℤ → Marks

structure Traces (n g : ℕ) (x y : ℤ) (A : Finset (Finset ℤ)) (W : Finset ℤ) (M : Labels) : Prop where
  gap : y-x=(g:ℤ)
  gp : 0<g
  xl : 1≤x
  yr : y≤n
  small : W⊆Ground n
  sub : ∀ S∈A,S⊆W
  left : ∀ S∈A,x∈S
  right : ∀ S∈A,y∈S
  pair : ∀ S∈A,∀ T∈A,S≠T → IsAP (S∩T)
  valid : ∀ S∈A,Valid x y S (M S)

variable {M : Labels}

def side (A : Finset (Finset ℤ)) (M : Labels) (h p : ℕ) (b : Bool) :=
  ∑ S∈A,(M S h p b).card

def due (A : Finset (Finset ℤ)) (M : Labels) (h p : ℕ) :=
  side A M h p true + side A M h p false

theorem multiple (div : h∣g) (hp : p∈(g/h).primeFactors) : h*p∣g :=
  (Nat.mul_dvd_mul_left h (Nat.dvd_of_mem_primeFactors hp)).trans (dvd_of_eq (Nat.mul_div_cancel' div))

theorem Traces.one (l : Traces n g x y A W M) (div : h∣g) (hp : p∈(g/h).primeFactors) (b : Bool) :
    side A M h p b=0 ∨ ∃ S∈A,side A M h p b=(M S h p b).card ∧ (M S h p b).Nonempty := by
  by_cases hit : ∃ S∈A,(M S h p b).Nonempty
  swap
  · exact .inl (Finset.sum_eq_zero fun S hs =>
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun ne => hit ⟨S,hs,ne⟩))
  obtain ⟨S,hs,ne⟩ := hit
  have fail (T) (ht : T∈A) (occ : (M T h p b).Nonempty) : Break x y T (h*p) p b := by
    obtain ⟨z,hz⟩ := occ
    have m := (l.valid T ht).all h p b z hz
    unfold Break
    rw [Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hp).pos]
    exact ⟨m.mid,z,m.side,m.line,m.coarse,m.fail⟩
  refine .inr ⟨S,hs,?_,ne⟩
  apply Finset.sum_eq_single_of_mem S hs
  intro T ht diff
  apply Finset.card_eq_zero.mpr
  apply Finset.not_nonempty_iff_eq_empty.mp
  intro more
  exact unique_break l.gap l.gp (Finset.mem_inter.mpr ⟨l.left S hs,l.left T ht⟩)
    (multiple div hp) (dvd_mul_left ..) (fail S hs ne) (fail T ht more) (l.pair S hs T ht diff.symm)

theorem Traces.limit (l : Traces n g x y A W M) (div : h∣g) (hp : p∈(g/h).primeFactors) (b : Bool) :
    side A M h p b≤4 := by
  rcases l.one div hp b with e|⟨S,s,e,_⟩
  · omega
  exact e.le.trans ((l.valid S s).few ..)

/-- The finer run cannot be filled by another trace either. Its intersection
with the charging trace would then fill the missing segment. -/
theorem Traces.open_site {b : Bool} (l : Traces n g x y A W M) (s : S∈A) (div : h∣g)
    (m : Miss x y S h p b z) : z∈run A W x y (h*p)\port A W x y h p := by
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨l.sub S s m.mem,m.out,m.line,S,s,m.mid.mono (dvd_mul_right ..),m.coarse⟩,?_⟩
  intro bad
  obtain ⟨_,_,dz,T,t,a,u⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp bad).1
  have ne : S≠T := by rintro rfl; exact m.fail u
  obtain ⟨_,_,rep⟩ := actual_step (l.pair _ s _ t ne)
  have xh := Finset.mem_inter.mpr ⟨l.left S s,l.left T t⟩
  have step := step_dvd l.gap l.gp rep xh div (fun w i j d =>
    Finset.mem_inter.mpr ⟨m.mid w i j d,a w i j d⟩)
  have zh := Finset.mem_inter.mpr ⟨m.mem,u _ (by omega) (by omega) dz⟩
  exact m.fail (fun w i j d => (Finset.mem_inter.mp ((fill rep xh zh).mono step w i j d)).1)

theorem Traces.link (l : Traces n g x y A W M) (div : h∣g) (hp : p∈(g/h).primeFactors) :
    due A M h p + (port A W x y h p).card ≤ (run A W x y (h*p)).card := by
  let V := run A W x y (h*p)\port A W x y h p
  have part (b) : side A M h p b≤(V.filter fun z => decide (x≤z)=b).card := by
    rcases l.one div hp b with e|⟨S,s,e,_⟩
    · omega
    refine e.le.trans (Finset.card_le_card ?_)
    intro z hz
    have m := (l.valid S s).all h p b z hz
    exact Finset.mem_filter.mpr ⟨l.open_site s div m,m.side⟩
  have le : due A M h p≤V.card := by
    have a := Nat.add_le_add (part true) (part false)
    apply a.trans_eq
    simpa using Finset.card_filter_add_card_filter_not (s:=V) (fun z => x≤z)
  exact (Nat.add_le_add_right le _).trans_eq (Finset.card_sdiff_add_card_eq_card port_sub)

def cap (s h : ℕ) := min 8 (s/h)

theorem Traces.limited (l : Traces n g x y A W M) (div : h∣g) (hp : p∈(g/h).primeFactors) :
    due A M h p ≤ cap (n-1-g) (h*p) := by
  refine le_min (Nat.add_le_add (l.limit div hp true) (l.limit div hp false))
    ((Nat.le_add_right ..).trans ((l.link div hp).trans
      (length l.gap l.gp l.xl l.yr l.small (multiple div hp))))

variable {b : Bool}

private def dist (x z : ℤ) := (z-x).natAbs
private def atDist (x : ℤ) (b : Bool) (d : ℕ) := if b then x+d else x-d

private theorem between {w : ℤ} {d : ℕ} (s : decide (x≤w)=b) (l : d≤dist x w) :
    min x w≤atDist x b d ∧ atDist x b d≤max x w := by
  unfold atDist
  unfold dist at l
  cases b <;> simp at s ⊢ <;> omega

private theorem line {d u : ℕ} (a : d∣u) : (d:ℤ)∣atDist x b u-x := by
  unfold atDist
  split
  · rw [add_sub_cancel_left];exact_mod_cast a
  rw [show x-(u:ℤ)-x= -(u:ℤ) by omega,dvd_neg]
  exact_mod_cast a

/-- On the shorter side the last common multiple is filled by intersection.
Fewer than r sites at stride hp remain beyond that multiple. -/
private theorem shorter {v : ℤ} (l : Traces n g x y A W M) (div : h∣g)
    (s : S∈A) (u : T∈A) (ne : S≠T) (pp : 0<p) (pr : 0<r)
    (a : z∈M S h p b) (last : ∀ w∈M S h p b,dist x w≤dist x z)
    (c : v∈M T h r b) (lt : dist x z≤dist x v) :
    (M S h p b).card<r := by
  let f := fun w => dist x w/(h*p)
  have hp := Nat.mul_pos (Nat.pos_of_dvd_of_pos div l.gp) pp
  have eq (w) (m : w∈M S h p b) : h*p*f w=dist x w :=
    Nat.mul_div_cancel' (Int.natCast_dvd.mp ((l.valid S s).all _ _ _ _ m).line)
  let k := r*(f z/r)
  let d := h*p*k
  let w := atDist x b d
  have le : d≤dist x z := by
    rw [←eq z a]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have az := (l.valid S s).all _ _ _ _ a
  have av := (l.valid T u).all _ _ _ _ c
  have bz := between az.side le
  have bv := between av.side (le.trans lt)
  have zw : w∈S∩T := Finset.mem_inter.mpr
    ⟨az.coarse _ bz.1 bz.2 (line (dvd_mul_right ..)),av.coarse _ bv.1 bv.2
      (line (by unfold d k;rw [show h*p*(r*(f z/r))=h*r*(p*(f z/r)) by ring];exact dvd_mul_right ..))⟩
  obtain ⟨_,_,ap⟩ := actual_step (l.pair S s T u ne)
  have xh := Finset.mem_inter.mpr ⟨l.left S s,l.left T u⟩
  have dv := step_dvd l.gap l.gp ap xh div (fun t i j d =>
    Finset.mem_inter.mpr ⟨az.mid t i j d,av.mid t i j d⟩)
  have whole := (fill ap xh zw).mono dv
  have span (t) (m : t∈M S h p b) : k<f t ∧ f t≤f z := by
    have ms := (l.valid S s).all h p b t m
    refine ⟨?_,Nat.div_le_div_right (last t m)⟩
    by_contra! fail
    have small : dist x t≤d := (eq t m).symm.le.trans (Nat.mul_le_mul_left _ fail)
    apply ms.fail
    intro j a c dt
    have := ms.side
    have bounds : min x w≤j ∧ j≤max x w := by
      unfold w atDist
      unfold dist at small
      cases b <;> simp at this ⊢ <;> omega
    exact (Finset.mem_inter.mp (whole j bounds.1 bounds.2 dt)).1
  have size := Finset.card_le_card_of_injOn f
    (show Set.MapsTo f (M S h p b) (Finset.Ioc k (f z)) from
      fun t m => Finset.mem_Ioc.mpr (span _ m)) (by
      intro i ai j aj same
      have ee : dist x i=dist x j := by rw [←eq i ai,←eq j aj,same]
      have si := ((l.valid S s).all _ _ _ _ ai).side
      have sj := ((l.valid S s).all _ _ _ _ aj).side
      unfold dist at ee
      cases b <;> simp at si sj <;> omega)
  rw [Nat.card_Ioc] at size
  have := Nat.mod_add_div (f z) r
  have := Nat.mod_lt (f z) pr
  unfold k at size
  omega

theorem Traces.mutual (l : Traces n g x y A W M) (div : h∣g)
    (hp : p∈(g/h).primeFactors) (hr : r∈(g/h).primeFactors) (ne : p≠r) (b : Bool) :
    side A M h p b < r ∨ side A M h r b < p ∨ side A M h p b + side A M h r b ≤ 4 := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have pr := (Nat.prime_of_mem_primeFactors hr).pos
  rcases l.one div hp b with z|⟨S,s,e,ns⟩
  · omega
  rcases l.one div hr b with z|⟨T,t,i,nt⟩
  · omega
  rw [e,i]
  by_cases same : S=T
  · subst T
    exact Or.inr (Or.inr ((l.valid S s).joint h p r b ne))
  obtain ⟨z,a,az⟩ := Finset.exists_max_image _ (dist x) ns
  obtain ⟨v,c,av⟩ := Finset.exists_max_image _ (dist x) nt
  rcases le_total (dist x z) (dist x v) with f|f
  · exact Or.inl (shorter l div s t same pp pr a az c f)
  exact Or.inr (Or.inl (shorter l div t s (Ne.symm same) pr pp c av a f))

abbrev Rates := ℕ → ℕ → ℕ

/-- All rates are in units of 1/6000. -/
abbrev unit : ℕ := 6000

def residual (v : Rates) (h p : ℕ) := unit-v h p

def common (s q h : ℕ) (v : Rates) :=
  if 2∣q ∧ 3∣q ∧ 40<4*cap s (h*2)+3*cap s (h*3) then
    min (residual v h 2/4) (residual v h 3/3) else 0

def saved (s q h : ℕ) (v : Rates) :=
  common s q h v * (4*cap s (h*2)+3*cap s (h*3)-40)

def expense (s q h : ℕ) (v : Rates) :=
  (∑ p∈q.primeFactors,residual v h p * cap s (h*p)) - saved s q h v

theorem Traces.joint (l : Traces n g x y A W M) (div : h∣g)
    (two : 2∈(g/h).primeFactors) (three : 3∈(g/h).primeFactors) :
    4*due A M h 2 + 3*due A M h 3 ≤ 40 := by
  have each (b) : 4*side A M h 2 b+3*side A M h 3 b≤20 := by
    have := l.limit div two b
    have := l.limit div three b
    have := l.mutual div two three (by decide) b
    omega
  have := each true
  have := each false
  unfold due
  omega

private theorem two_le {P : Finset ℕ} (a : 2∈P) (b : 3∈P) (f : ℕ → ℕ) :
    f 2+f 3≤∑ i∈P,f i := by
  have u := Finset.sum_le_sum_of_subset (show ({2,3}:Finset ℕ)⊆P from by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption) (f:=f)
  simpa using u

theorem Traces.total (l : Traces n g x y A W M) (div : h∣g) (v : Rates) :
    (∑ p∈(g/h).primeFactors,residual v h p * due A M h p) ≤ expense (n-1-g) (g/h) h v := by
  let s := n-1-g
  let q := g/h
  let f := fun p => residual v h p * (cap s (h*p)-due A M h p)
  have delta : saved s q h v ≤ ∑ p∈q.primeFactors,f p := by
    unfold saved common
    split
    swap
    · simp
    rename_i cond
    have np : q≠0 := (Nat.div_pos (Nat.le_of_dvd l.gp div) (Nat.pos_of_dvd_of_pos div l.gp)).ne'
    have a := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,cond.1,np⟩
    have b := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,cond.2.1,np⟩
    apply le_trans _ (two_le a b f)
    let w := min (residual v h 2/4) (residual v h 3/3)
    have c : w*4≤residual v h 2 := (Nat.le_div_iff_mul_le (by decide : 0<4)).mp (min_le_left ..)
    have d : w*3≤residual v h 3 := (Nat.le_div_iff_mul_le (by decide : 0<3)).mp (min_le_right ..)
    have old := l.joint div a b
    have diff : 4*cap s (h*2)+3*cap s (h*3)-40 ≤
        4*(cap s (h*2)-due A M h 2)+3*(cap s (h*3)-due A M h 3) := by omega
    apply (Nat.mul_le_mul_left w diff).trans
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ c) (Nat.mul_le_mul_right _ d)
  have eq (p) (hp : p∈q.primeFactors) :
      residual v h p * due A M h p + f p = residual v h p * cap s (h*p) := by
    unfold f
    rw [←Nat.mul_add,Nat.add_sub_of_le (l.limited div hp)]
  have sum := Finset.sum_congr (s₁:=q.primeFactors) rfl eq
  rw [Finset.sum_add_distrib] at sum
  apply Nat.le_sub_of_add_le
  exact (Nat.add_le_add_left delta _).trans_eq sum

end
end JSP233.GradeFourth
