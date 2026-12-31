module

public import Erdos272.Graded.N339.GradeCorner

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}

theorem between {T : Finset ℤ} {t : ℤ} {a b : ℕ} (ht : 0≤t)
    (sub : ∀ z∈T,(a:ℤ)≤z ∧ z≤b)
    (modulo : ∀ z∈T,(d:ℤ)∣z-t) : T.card≤(b-a)/d+1 := by
  have inj : Set.InjOn Int.toNat (T : Set ℤ) := by
    intro i hi j hj eq
    have := sub i hi
    have := sub j hj
    omega
  rw [←Finset.card_image_of_injOn inj]
  apply APExterior50.actual_residue_interval_card (a:=t.toNat)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := sub x hx
    exact Finset.mem_Icc.mpr (by omega)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply Nat.modEq_of_dvd
    have := sub x hx
    rw [Int.toNat_of_nonneg (by omega : 0≤x),Int.toNat_of_nonneg ht]
    exact modulo x hx

theorem band {T : Finset ℤ} {t : ℤ} {a b M : ℕ} (ht : 0≤t)
    (sub : ∀ z∈T,(a:ℤ)≤z ∧ z≤b)
    (modulo : ∀ z∈T,(d:ℤ)∣z-t) (le : b<a+M*d) : T.card≤M := by
  rcases T.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  have := sub z hz
  refine (between ht sub modulo).trans ?_
  apply Nat.succ_le_of_lt
  have pos : 0<d := by by_contra! h; rw [show d=0 by omega,Nat.mul_zero] at le; omega
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  omega

private theorem strip {a b x y m q : ℕ}
    (tot : a+b≤q) (fit : 2*m≤q) (u : x≤a) (v : y≤b) (s : x≤m) (t : y≤m) :
    x*b+a*y≤m*(q-m)+x*y := by
  by_cases l : a≤m
  · have i : x*b+a*y≤a*b+x*y := by
      have := Nat.zero_le ((a-x)*(b-y))
      zify [u,v] at *
      nlinarith only [this]
    have j : a*b≤m*(q-m) := by
      have r := Nat.mul_le_mul_left a tot
      have z := Nat.zero_le ((m-a)*(q-m-a))
      zify [show m+a≤q by omega,l,show m≤q by omega,show a≤q-m by omega] at *
      nlinarith only [r,z]
    omega
  by_cases h : b≤m
  · have i : x*b+a*y≤a*b+x*y := by
      have := Nat.zero_le ((a-x)*(b-y))
      zify [u,v] at *
      nlinarith only [this]
    have j : a*b≤m*(q-m) := by
      have p := Nat.mul_le_mul_left b tot
      have z := Nat.zero_le ((m-b)*(q-m-b))
      zify [h,show m≤q by omega,show b≤q-m by omega] at *
      nlinarith only [p,z]
    omega
  have p := Nat.mul_le_mul_left m tot
  have i := Nat.mul_le_mul_left (a-x) t
  have j := Nat.mul_le_mul_left (b-m) s
  zify [u,show m≤b by omega,show m≤q by omega] at *
  nlinarith only [p,i,j]

noncomputable def coreRows (F : Finset (Finset ℤ)) (n d M : ℕ) :=
  (StepAP F d).filter fun S => S⊆middle n (M*d)

/-- On the line of step d at most M rows of either orientation
are lost when M*d sites are trimmed from each end. -/
theorem rim {M : ℕ} (law : Legal (Ground n) F) (fit : 2*M≤(n-1)/d+2)
    (room : M*d≤n) :
    (StepAP F d).card≤M*((n-1)/d+2-M)+(coreRows F n d M).card := by
  let A := StepAP F d
  rcases A.eq_empty_or_nonempty with empty|ne
  · change A.card≤_
    simp [empty]
  obtain ⟨c,cm,common⟩ := common_root law ne
  have cc := (mem_ground n _).mp cm
  let W := line n d c
  let L := W.filter (fun z => z≤c)
  let H := W.filter (fun z => c≤z)
  let X := L.filter (fun z => z≤((M*d:ℕ):ℤ))
  let Y := H.filter (fun z => ((n:ℤ)-↑(M*d))<z)
  have dims : L.card+H.card≤(n-1)/d+2 := by
    have one : L∩H⊆{c} := by
      intro z hz
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_singleton.mpr (le_antisymm (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
    have s := Finset.card_le_card one
    have top := (Finset.card_le_card (show L∪H⊆W from Finset.union_subset
      (Finset.filter_subset ..) (Finset.filter_subset ..))).trans (line_card cm)
    rw [Finset.card_singleton] at s
    have := Finset.card_union_add_card_inter L H
    omega
  have ls : X⊆L := Finset.filter_subset ..
  have hs : Y⊆H := Finset.filter_subset ..
  have xl : X.card≤M := by
    apply band (t:=c) (a:=1) (b:=M*d) (d:=d) (by omega) _ _ (by omega)
    · intro z hz
      have := (mem_ground n _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp (ls hz)).1).1
      exact ⟨by omega,(Finset.mem_filter.mp hz).2⟩
    exact fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp (ls hz)).1).2
  have yr : Y.card≤M := by
    apply band (t:=c) (a:=n-M*d+1) (b:=n) (d:=d) (by omega) _ _ (by omega)
    · intro z hz
      have := (Finset.mem_filter.mp hz).2
      exact ⟨by omega,((mem_ground n _).mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp (hs hz)).1).1).2⟩
    exact fun _ hz => (Finset.mem_filter.mp (Finset.mem_filter.mp (hs hz)).1).2
  let B := A.filter fun S => ¬S⊆middle n (M*d)
  have inc : B.image (fun S => (Low S,High S)) ⊆ X ×ˢ H ∪ L ×ˢ Y := by
    intro p hp
    obtain ⟨S,s,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp s
    obtain ⟨u,ap⟩ := ap_at mem
    have whole : S⊆W := fun _ h => Finset.mem_filter.mpr
      ⟨law.1 S (subset F d mem) h,apAt_dvd_sub ap (common S mem) h⟩
    have a := low_spec (isAP_nonempty (is_ap mem))
    have b := high_spec (isAP_nonempty (is_ap mem))
    have l : Low S∈L := Finset.mem_filter.mpr ⟨whole a.1,a.2 _ (common S mem)⟩
    have h : High S∈H := Finset.mem_filter.mpr ⟨whole b.1,b.2 _ (common S mem)⟩
    by_cases left : Low S≤((M*d:ℕ):ℤ)
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨l,left⟩,h⟩)
    have right : (n:ℤ)-↑(M*d)<High S := by
      by_contra! m
      apply out
      intro z hz
      have := a.2 z hz
      have := b.2 z hz
      exact Finset.mem_Icc.mpr (by omega)
    exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨l,Finset.mem_filter.mpr ⟨h,right⟩⟩)
  have bound := Finset.card_le_card inc
  rw [endpoints (show B⊆StepAP F d from Finset.filter_subset ..)] at bound
  have up := Finset.card_union_add_card_inter (X ×ˢ H) (L ×ˢ Y)
  have sub : X ×ˢ Y⊆(X ×ˢ H)∩(L ×ˢ Y) := by
    intro p hp
    obtain ⟨x,y⟩ := Finset.mem_product.mp hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨x,hs y⟩,Finset.mem_product.mpr ⟨ls x,y⟩⟩
  have down := Finset.card_le_card sub
  rw [Finset.card_product, Finset.card_product] at up
  rw [Finset.card_product] at down
  have price := strip dims fit (Finset.card_le_card ls) (Finset.card_le_card hs) xl yr
  have split : (coreRows F n d M).card+B.card=(StepAP F d).card :=
    Finset.card_filter_add_card_filter_not (s:=A) (fun S => S⊆middle n (M*d))
  omega

end JSP233.GradeCorner
