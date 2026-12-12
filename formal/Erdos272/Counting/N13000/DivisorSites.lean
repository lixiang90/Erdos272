module

public import Erdos272.Counting.N18000.AnchorSites

@[expose] public section
namespace JSP233.DivisorWindow
open StarCompletion APGeometry
open scoped Classical BigOperators
set_option autoImplicit false

/-- One proper cancellation test suffices. The denominator itself also works. -/
def factor (q : ℕ) :=
  if 2∣q then 2 else if 3∣q then 3 else if 5∣q then 5 else q

private theorem divides {q : ℕ} (h : 1<q) : 1<factor q ∧ factor q∣q := by
  unfold factor
  split_ifs <;> first | exact ⟨h,dvd_refl _⟩ | omega

def count (a q : ℕ) :=
  let b := a-1
  if q=1 then 2*b else b+(b-q)-(b/factor q+(b-q)/factor q)

def numerators (a q : ℕ) : Finset ℤ :=
  let b : ℤ := ↑(a-1:ℕ)
  (Finset.Icc ((q:ℤ)-b) b).filter fun i => q=1 ∨ ¬(factor q:ℤ)∣i

private theorem numerator_bound {a q : ℕ} (lo : 1≤q) (hi : q<a) :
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
  have h := (divides (by omega : 1<q)).1
  have pos : (0:ℤ)<p := by exact_mod_cast (show 0<p by exact lt_trans Nat.zero_lt_one h)
  let J := Finset.Icc (-((↑((b-q)/p:ℕ)):ℤ)) (↑(b/p:ℕ):ℤ)
  have low : (((b-q)/p:ℕ):ℤ)*p≤(b:ℤ)-q := by
    rw [←Nat.cast_sub (by dsimp [b]; omega : q≤b)]
    exact_mod_cast Nat.div_mul_le_self (b-q) p
  have high : ((b/p:ℕ):ℤ)*p≤(b:ℤ) := by exact_mod_cast Nat.div_mul_le_self b p
  have sub : J.image (fun i => i*(p:ℤ)) ⊆ I.filter (fun i => (p:ℤ)∣i) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,dvd_mul_left _ _⟩
    · linarith only [low,mul_le_mul_of_nonneg_right l pos.le]
    · exact (mul_le_mul_of_nonneg_right r pos.le).trans high
  have paid := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun i j eq => mul_right_cancel₀ pos.ne' eq)] at paid
  have interval (u v : ℕ) : (Finset.Icc (-(v:ℤ)) (u:ℤ)).card=u+v+1 := by
    rw [Int.card_Icc]; omega
  have len : J.card=b/p+(b-q)/p+1 := interval _ _
  have split := Finset.card_filter_add_card_filter_not (s:=I) (fun i => (p:ℤ)∣i)
  unfold numerators count
  simp only [one,false_or,ite_false]
  change (I.filter fun i => ¬(p:ℤ)∣i).card≤b+(b-q)-(b/p+(b-q)/p)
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
cannot be cancelled by the chosen factor. Both end distances only shrink. -/
private theorem locate {x y z : ℤ} {a : ℕ} (q : ℕ) (pos : 1≤q) (short : q<a)
    (div : q∣(y-x).toNat) (i : ℤ) (left : (q:ℤ)-i≤↑(a-1:ℕ))
    (right : i≤↑(a-1:ℕ)) (eq : (y-x)*i=(z-x)*q) : z∈region x y a := by
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    by_cases ok : q=1 ∨ ¬(factor q:ℤ)∣i
    · refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨pos,short⟩,div⟩,?_⟩
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,right⟩,ok⟩,?_⟩
      rw [eq,Int.mul_ediv_cancel _ (by omega : (q:ℤ)≠0)]
      omega
    push Not at ok
    let p := factor q
    obtain ⟨hp,d⟩ := divides (by omega : 1<q)
    obtain ⟨r,hr⟩ := d
    obtain ⟨j,hj⟩ := ok.2
    have nonzero : 0<r := Nat.pos_of_mul_pos_left (by rw [←hr]; exact pos : 0<factor q*r)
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
      dsimp only [p] at *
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

theorem region_bound (x y : ℤ) (a : ℕ) :
    (region x y a).card ≤ ∑ q∈(Finset.Ico 1 a).filter (fun q => q∣(y-x).toNat), count a q := by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
  exact Finset.card_image_le.trans (numerator_bound lo hi)

#print axioms covered
#print axioms region_bound
end JSP233.DivisorWindow
