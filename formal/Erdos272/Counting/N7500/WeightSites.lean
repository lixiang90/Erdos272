module

public import Erdos272.Counting.N10000.SpacingMass

@[expose] public section
namespace JSP233.WeightWindow
open StarCompletion APGeometry
open scoped Classical BigOperators
set_option autoImplicit false

/-- Cancel two distinct small prime factors when both are available. -/
def factor (q : ℕ) :=
  if 2∣q then 2 else if 3∣q then 3 else if 5∣q then 5 else q

private theorem divides {q : ℕ} (h : 1<q) : 1<factor q ∧ factor q∣q := by
  unfold factor
  split_ifs <;> first | exact ⟨h,dvd_refl _⟩ | omega

def other (q : ℕ) :=
  if 6∣q then 3 else if 10∣q then 5 else if 14∣q then 7 else
  if 15∣q then 5 else if 21∣q then 7 else if 35∣q then 7 else factor q

private theorem divides_other {q : ℕ} (h : 1<q) : 1<other q ∧ other q∣q := by
  unfold other
  split_ifs <;> first | exact divides h | omega

def multiples (b q p : ℕ) := b/p+(b-q)/p+1

def count (a q : ℕ) :=
  let b := a-1
  if q=1 then 2*b else b+(b-q)+1+multiples b q (Nat.lcm (factor q) (other q))
    -multiples b q (factor q)-multiples b q (other q)

def numerators (a q : ℕ) : Finset ℤ :=
  let b : ℤ := ↑(a-1:ℕ)
  (Finset.Icc ((q:ℤ)-b) b).filter fun i => q=1 ∨ (¬(factor q:ℤ)∣i ∧ ¬(other q:ℤ)∣i)

private theorem mult_card {b q p : ℕ} (qb : q≤b) (hp : 0<p) :
    ((Finset.Icc ((q:ℤ)-b) (b:ℤ)).filter fun i => (p:ℤ)∣i).card = multiples b q p := by
  let J := Finset.Icc (-((↑((b-q)/p:ℕ)):ℤ)) (↑(b/p:ℕ):ℤ)
  have pos : (0:ℤ)<p := by exact_mod_cast hp
  have eq : ((Finset.Icc ((q:ℤ)-b) (b:ℤ)).filter fun i => (p:ℤ)∣i) = J.image (fun i => i*(p:ℤ)) := by
    have iff (i : ℤ) : i∈J ↔ i*(p:ℤ)∈Finset.Icc ((q:ℤ)-b) (b:ℤ) := by
      simp only [J,Finset.mem_Icc,neg_le,Int.natCast_ediv,Int.le_ediv_iff_mul_le pos,
        Nat.cast_sub qb,neg_mul]
      omega
    ext z
    constructor
    · intro hz
      obtain ⟨mem,i,rfl⟩ := Finset.mem_filter.mp hz
      rw [mul_comm] at mem ⊢
      exact Finset.mem_image.mpr ⟨i,(iff i).mpr mem,rfl⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨(iff i).mp hi,dvd_mul_left _ _⟩
  rw [eq,Finset.card_image_of_injective _ (fun i j eq => mul_right_cancel₀ pos.ne' eq)]
  have interval (u v : ℕ) : (Finset.Icc (-(v:ℤ)) (u:ℤ)).card=u+v+1 := by
    rw [Int.card_Icc]; omega
  exact interval _ _

theorem numerator_bound {a q : ℕ} (lo : 1≤q) (hi : q<a) :
    (numerators a q).card≤count a q := by
  let b := a-1
  let I := Finset.Icc ((q:ℤ)-b) (b:ℤ)
  have size : I.card=b+(b-q)+1 := by dsimp [I,b]; rw [Int.card_Icc]; omega
  by_cases one : q=1
  · apply (Finset.card_le_card (show numerators a q⊆I from Finset.filter_subset _ _)).trans
    unfold count
    simp only [ite_eq_left one]
    dsimp only [b] at *
    omega
  let p := factor q
  let r := other q
  let D (u : ℕ) := I.filter fun i => (u:ℤ)∣i
  have hp : 0<p := lt_trans Nat.zero_lt_one (divides (by omega : 1<q)).1
  have hr : 0<r := lt_trans Nat.zero_lt_one (divides_other (by omega : 1<q)).1
  have eq : D p∩D r=D (Nat.lcm p r) := by
    ext i
    simp only [D,Finset.mem_inter,Finset.mem_filter,Int.natCast_dvd,Nat.lcm_dvd_iff]
    tauto
  have sub : numerators a q⊆I \ (D p∪D r) := by
    intro z hz
    obtain ⟨m,h⟩ := Finset.mem_filter.mp hz
    obtain ⟨u,v⟩ := h.resolve_left one
    exact Finset.mem_sdiff.mpr ⟨m,fun hu => (Finset.mem_union.mp hu).elim
      (fun hh => u (Finset.mem_filter.mp hh).2) (fun hh => v (Finset.mem_filter.mp hh).2)⟩
  have pay := (Finset.card_le_card sub).trans (Finset.card_sdiff_of_subset
    (Finset.union_subset (show D p⊆I from Finset.filter_subset _ _)
      (show D r⊆I from Finset.filter_subset _ _))).le
  have card (u) (h : 0<u) : (D u).card=multiples b q u := mult_card (by dsimp [b]; omega) h
  have sum := Finset.card_union_add_card_inter (D p) (D r)
  rw [eq,card _ (Nat.lcm_pos hp hr),card _ hp,card _ hr] at sum
  unfold count
  simp only [one,ite_false]
  change _ ≤ b+(b-q)+1+multiples b q (Nat.lcm p r)-multiples b q p-multiples b q r
  omega

def grid (x y : ℤ) (a q : ℕ) : Finset ℤ :=
  (numerators a q).image fun i => x+((y-x)*i)/q

def region (x y : ℤ) (a : ℕ) : Finset ℤ :=
  ((Finset.Ico 1 a).filter fun q => q∣(y-x).toNat).biUnion (grid x y a)

private theorem shrink {p : ℕ} {z b : ℤ} (hp : 1<p) (hb : 0≤b)
    (le : (p:ℤ)*z≤b) : z≤b := by
  by_contra! bad
  have pos : 1≤(p:ℤ) := by omega
  nlinarith only [le,bad,mul_le_mul_of_nonneg_right pos (show 0≤z by omega)]

/-- Reduce the displacement from the first anchor until its numerator
cannot be cancelled by either chosen factor. Both end distances only shrink. -/
private theorem locate {x y z : ℤ} {a : ℕ} (q : ℕ) (pos : 1≤q) (short : q<a)
    (div : q∣(y-x).toNat) (i : ℤ) (left : (q:ℤ)-i≤↑(a-1:ℕ))
    (right : i≤↑(a-1:ℕ)) (eq : (y-x)*i=(z-x)*q) : z∈region x y a := by
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    by_cases ok : q=1 ∨ (¬(factor q:ℤ)∣i ∧ ¬(other q:ℤ)∣i)
    · refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos,short⟩,div⟩,?_⟩
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,right⟩,ok⟩,?_⟩
      rw [eq,Int.mul_ediv_cancel _ (by omega : (q:ℤ)≠0)]
      omega
    obtain ⟨p,hp,d,j,hj⟩ : ∃ p : ℕ, 1<p ∧ p∣q ∧ ∃ j : ℤ, i=(p:ℤ)*j := by
      have gt : 1<q := by by_contra! le; exact ok (.inl (by omega))
      by_cases h : (factor q:ℤ)∣i
      · exact ⟨_,(divides gt).1,(divides gt).2,h⟩
      have h' : (other q:ℤ)∣i := by by_contra miss; exact ok (.inr ⟨h,miss⟩)
      exact ⟨_,(divides_other gt).1,(divides_other gt).2,h'⟩
    obtain ⟨r,hr⟩ := d
    have nonzero : 0<r := Nat.pos_of_mul_pos_left (by rw [←hr]; exact pos : 0<p*r)
    have smaller : r<q := by rw [hr]; exact lt_mul_of_one_lt_left nonzero hp
    have hq : (q:ℤ)=(p:ℤ)*r := by exact_mod_cast hr
    rw [hj,hq] at left eq
    rw [hj] at right
    apply ih r smaller nonzero (smaller.trans short) (dvd_trans (by rw [hr]; exact dvd_mul_left _ _) div) j
    · apply shrink hp (Int.natCast_nonneg _)
      rw [mul_sub]
      exact left
    · exact shrink hp (Int.natCast_nonneg _) right
    · apply mul_left_cancel₀ (by omega : (p:ℤ)≠0)
      linear_combination eq

theorem covered {x y z : ℤ} {P : Finset ℤ} {a : ℕ} (xy : x<y) (ap : IsAP P)
    (short : P.card≤a) (hx : x∈P) (hy : y∈P) (hz : z∈P) : z∈region x y a := by
  obtain ⟨d,p,h,_⟩ := (isAP_iff_exists_APAt P).mp ap
  have line := apAt_eq_range h ⟨x,hx⟩
  have idx (t : ℤ) (ht : t∈P) :
      ∃ i∈Finset.range P.card, P.min' ⟨x,hx⟩+d*(i:ℤ)=t :=
    Finset.mem_image.mp (line ▸ ht : t∈(Finset.range P.card).image (fun i : ℕ => P.min' ⟨x,hx⟩+d*(i:ℤ)))
  obtain ⟨u,hu,xu⟩ := idx x hx
  obtain ⟨v,hv,yv⟩ := idx y hy
  obtain ⟨w,hw,zw⟩ := idx z hz
  simp only [Finset.mem_range] at hu hv hw
  have uv : u<v := by
    exact_mod_cast (lt_of_mul_lt_mul_left (show d*(u:ℤ)<d*(v:ℤ) by omega) h.1.le)
  have diff : y-x=d*↑(v-u:ℕ) := by rw [Nat.cast_sub uv.le]; linarith only [xu,yv]
  apply locate (v-u) (by omega) (by omega) _ ((w:ℤ)-u) (by omega) (by omega)
  · rw [diff,show z-x=d*((w:ℤ)-u) by linarith only [xu,zw]]
    ring
  · have dvd : ((v-u:ℕ):ℤ)∣(y-x).toNat := by
      rw [Int.toNat_of_nonneg (by omega : 0≤y-x),diff]
      exact dvd_mul_left _ _
    exact_mod_cast dvd

#print axioms numerator_bound
#print axioms covered
end JSP233.WeightWindow
