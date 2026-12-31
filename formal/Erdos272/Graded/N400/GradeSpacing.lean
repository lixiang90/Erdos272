module

public import Erdos272.Graded.N400.GradeContact
import all Erdos272.Graded.N400.GradeTwice

@[expose] public section
namespace JSP233.GradeContact
open SourceBridge208 FarCapacity112 StarCompletion APGeometry APCount41 MarkedPairCount20258
open scoped Classical
set_option autoImplicit false

variable {A : Finset (Finset ℤ)} {P : Finset ℤ → Finset ℤ} {S T : Finset ℤ}
  {n d a b k o : ℕ}

def reach (n d a b k o : ℕ) :=
  let w := (n-1)/d+1
  let old := overlap a b k o w
  if n≤499 ∧ k<a then
    min old (k*o+min ((w-1-k)/(a-k)) (2+(b+k-1)/(a-k)))
  else old

/-- Order by right endpoints. Each new interval contributes at least r fresh steps. -/
private theorem packed {α : Type} {I : Finset α} (H : α → ℤ) {r L U : ℤ}
    (sep : ∀ i∈I,∀ j∈I,i≠j → H i≤H j → H i+r≤H j)
    (base : L≤U) (ends : ∀ i∈I,L+r≤H i ∧ H i≤U) : L+I.card*r≤U := by
  induction I using Finset.strongInductionOn generalizing U with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h|h
    · simpa [h] using base
    obtain ⟨j,hj,maximal⟩ := Finset.exists_max_image I H h
    have sub := Finset.erase_subset j I
    have prev := ih _ (Finset.erase_ssubset hj) (U:=H j-r)
      (fun i hi t ht => sep i (sub hi) t (sub ht)) (by have := ends j hj; omega)
      (fun i hi => ⟨(ends i (sub hi)).1, le_sub_iff_add_le.mpr
        (sep i (sub hi) j hj (Finset.mem_erase.mp hi).1 (maximal i (sub hi)))⟩)
    rw [← Finset.card_erase_add_one hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have := ends j hj
    omega

private theorem span {z p : ℤ} (step : APAt z p S) (ne : S.Nonempty) :
    High S-Low S=z*((S.card:ℤ)-1) := by
  simpa only [High,Low,dite_eq_left ne] using apAt_span_eq step ne

set_option maxHeartbeats 900000 in
private theorem spaced (law : Legal (Ground n) A) (core : ∀ S∈A,MaximumAPCore S (P S))
    (sub : ∀ S∈A,P S⊆Ground n) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (size : ∀ S∈A,a+1≤(P S).card) (top : ∀ S∈A,(P S).card≤b)
    (few : ∀ S∈A,(S\P S).card≤k)
    (x : ℤ) (ht : T∈A) (small : k<a) :
    ((fibre A P x).filter fun S => (P T∩P S).Nonempty).card≤
      min (((n-1)/d-k)/(a-k)) (2+(b+k-1)/(a-k)) := by
  let I := (fibre A P x).filter fun S => (P T∩P S).Nonempty
  let r := (d:ℤ)*(↑(a-k):ℤ)
  let H := fun S => High (P S)
  have mem {S} (m : S∈I) := Finset.mem_filter.mp (Finset.mem_filter.mp m).1
  have ne S (h : S∈A) : (P S).Nonempty := Finset.card_pos.mp (by have := size S h; omega)
  obtain ⟨p,ap⟩ := step T ht
  have pos : 0<d := by exact_mod_cast ap.1
  have wide S (h : S∈A) : (d:ℤ)*k+r≤H S-Low (P S) := by
    obtain ⟨q,s⟩ := step S h
    have eq := span s (ne S h)
    change _ ≤ High (P S)-_
    rw [eq]
    unfold r
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by have := size S h; omega) ap.1.le
  have close S (m : S∈I) V (h : V∈I) (diff : S≠V) (le : H S≤H V) :
      H S≤Low (P V)+(d:ℤ)*k := by
    obtain ⟨ms,xs⟩ := mem m
    obtain ⟨mv,xv⟩ := mem h
    obtain ⟨q,s⟩ := step S ms
    obtain ⟨w,v⟩ := step V mv
    have cap := GradeTwice.overlap law ms mv diff (core S ms).1 (core V mv) s v dvd_rfl
      (Finset.mem_sdiff.mp xs).1 xv (few V mv)
    have same {u y} (hu : u∈P S) (hy : y∈P V) : (d:ℤ)∣y-u := by
      obtain ⟨z,hz⟩ := (Finset.mem_filter.mp m).2
      obtain ⟨t,ht⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨zt,zs⟩ := Finset.mem_inter.mp hz
      obtain ⟨tt,tv⟩ := Finset.mem_inter.mp ht
      rw [show y-u=(y-t)+(t-z)+(z-u) by ring]
      exact dvd_add (dvd_add (apAt_dvd_sub v tv hy) (apAt_dvd_sub ap zt tt)) (apAt_dvd_sub s hu zs)
    obtain ⟨ls,sl⟩ := low_spec (ne S ms)
    obtain ⟨rs,sr⟩ := high_spec (ne S ms)
    obtain ⟨lv,_⟩ := low_spec (ne V mv)
    have rv := (high_spec (ne V mv)).1
    by_cases inside : Low (P V)≤Low (P S)
    · have inc : P S⊆P V := fun u hu => apAt_fill v lv rv (inside.trans (sl _ hu))
        ((sr _ hu).trans le) (by simpa using dvd_neg.mpr (same hu lv))
      rw [Finset.inter_eq_left.mpr inc] at cap
      have := size S ms
      omega
    by_cases touch : Low (P V)≤H S
    · have l := apAt_fill s ls rs (le_of_not_ge inside) touch (same ls lv)
      have u := apAt_fill v lv rv touch le (by simpa using dvd_neg.mpr (same rs lv))
      exact (sub_le_iff_le_add'.mp (GradeTwice.gap s v dvd_rfl cap l lv rs u))
    have nn : 0≤(d:ℤ)*k := by positivity
    omega
  have sep S (m : S∈I) V (h : V∈I) (diff : S≠V) (le : H S≤H V) : H S+r≤H V := by
    have := close S m V h diff le
    have := wide V (mem h).1
    omega
  change I.card≤_
  rcases I.eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨V,hv,last⟩ := Finset.exists_max_image I H he
  have ground S (m : S∈I) : 1+(d:ℤ)*k+r≤H S ∧ H S≤n := by
    have h := (mem m).1
    have g := fun z hz => (mem_ground n z).mp (sub S h hz)
    have l := (g _ (low_spec (ne S h)).1).1
    have := wide S h
    exact ⟨by omega,(g _ (high_spec (ne S h)).1).2⟩
  have rp : 0≤r := by unfold r; positivity
  apply le_min
  · have p := packed H sep (L:=1+(d:ℤ)*k) (U:=(n:ℤ)) (by have := ground V hv; omega) ground
    have q : (I.card*(a-k)+k)*d≤n-1 := by
      have h : ((I.card:ℤ)*(↑(a-k):ℤ)+k)*d≤(↑(n-1):ℤ) := by
        unfold r at p
        rw [add_mul,mul_comm (k:ℤ),mul_assoc,mul_comm (↑(a-k):ℤ)]; omega
      exact_mod_cast h
    apply (Nat.le_div_iff_mul_le (by omega : 0<a-k)).mpr
    have := (Nat.le_div_iff_mul_le pos).mpr q
    omega
  · let L := Low (P T)-r
    let U := High (P T)+(d:ℤ)*k
    have len := span ap (ne T ht)
    have inter S (m : S∈I) : Low (P T)≤H S ∧ Low (P S)≤High (P T) := by
      obtain ⟨z,hz⟩ := (Finset.mem_filter.mp m).2
      obtain ⟨zt,zs⟩ := Finset.mem_inter.mp hz
      have h := ne S (mem m).1
      exact ⟨((low_spec (ne T ht)).2 z zt).trans ((high_spec h).2 z zs),
        ((low_spec h).2 z zs).trans ((high_spec (ne T ht)).2 z zt)⟩
    have inc := Finset.erase_subset V I
    have nn : 0≤(d:ℤ)*k := by positivity
    have p := packed (I:=I.erase V) H (L:=L) (U:=U)
      (fun S m W h => sep S (inc m) W (inc h))
      (by have z := wide T ht; unfold L U; unfold H at z; omega)
      (fun S m => by
        have hit := inter S (inc m)
        have q := close S (inc m) V hv (Finset.mem_erase.mp m).1 (last _ (inc m))
        have := inter V hv
        unfold L U
        omega)
    have bound : ((I.erase V).card:ℤ)*r≤(d:ℤ)*(↑(b+k-1):ℤ)+r := by
      have h := mul_le_mul_of_nonneg_left
        (show ((P T).card:ℤ)-1+k≤(↑(b+k-1):ℤ) by have := top T ht; omega) ap.1.le
      rw [mul_add] at h
      unfold L U at p
      omega
    have q : (I.erase V).card*(a-k)≤b+k-1+(a-k) := by
      have h := (mul_le_mul_iff_right₀ ap.1).mp
        (show (d:ℤ)*((I.erase V).card*(↑(a-k):ℤ))≤d*((↑(b+k-1):ℤ)+(↑(a-k):ℤ)) by
          rw [mul_left_comm,mul_add]; exact bound)
      exact_mod_cast h
    have atmost := (Nat.le_div_iff_mul_le (by omega : 0<a-k)).mpr q
    rw [Nat.add_div_right _ (by omega)] at atmost
    have := Finset.card_erase_add_one hv
    omega

theorem reached (law : Legal (Ground n) A) (core : ∀ S∈A,MaximumAPCore S (P S))
    (sub : ∀ S∈A,P S⊆Ground n) (step : ∀ S∈A,∃ p,APAt (d:ℤ) p (P S))
    (size : ∀ S∈A,a+1≤(P S).card) (top : ∀ S∈A,(P S).card≤b)
    (few : ∀ S∈A,(S\P S).card≤k)
    (pair : ∀ t x,((A.filter (fun S => t∈P S)).filter (fun S => x∈S\P S)).card≤o)
    (x : ℤ) (T) (ht : T∈A) :
    ((fibre A P x).filter fun S => (T∩P S).Nonempty).card≤reach n d a b k o := by
  have old := contacts sub step size top few pair x T ht
  unfold reach
  dsimp only
  split
  case isFalse => exact old
  rename_i cond
  refine le_min old ?_
  let X := fibre A P x
  have inc : X⊆A := Finset.filter_subset _ _
  have cap (t : ℤ) : (X.filter fun S => t∈P S).card≤o := by
    apply (Finset.card_le_card ?_).trans (pair t x)
    intro S hs
    obtain ⟨m,i⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inc m,i⟩,(Finset.mem_filter.mp m).2⟩
  let B := X.filter fun S => (P T∩P S).Nonempty
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le
    (X.filter fun S => ((T\P T)∩P S).Nonempty) B).trans (Nat.add_le_add
      ((hits X (T\P T) P (fun t _ => cap t)).trans (Nat.mul_le_mul_right _ (few T ht))) ?_))
  · intro S hs
    obtain ⟨m,y,hy⟩ := Finset.mem_filter.mp hs
    obtain ⟨yt,ys⟩ := Finset.mem_inter.mp hy
    by_cases yp : y∈P T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,y,Finset.mem_inter.mpr ⟨yp,ys⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,y,Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨yt,yp⟩,ys⟩⟩)
  · exact spaced law core sub step size top few x ht cond.2

end JSP233.GradeContact
