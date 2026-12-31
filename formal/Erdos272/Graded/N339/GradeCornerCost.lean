module

public import Erdos272.Graded.N339.GradeLatticeGap

@[expose] public section
namespace JSP233.GradeCorner
open StarCompletion APGeometry APCount41 APClasses88404 GradeMass GradeBlank
open CosetWindow (line line_card)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n d r : ℕ} {F A : Finset (Finset ℤ)}
open FirstSparseCut20258 PrivatePairExistence Density41 SourceBridge208
variable {g m : ℕ} {J : Finset (ℤ × ℤ)} {c : ℤ}

private theorem count (pos : 0<d) (ok : ∀ p∈J,Inside n r d c p) (j : ℕ) :
    (J.filter fun p => gap d c p=j).card≤j-1 := by
  let U := J.filter fun p => gap d c p=j
  let a := fun p => (indices d c p).1
  have inside : U.image a ⊆ Finset.Ico 1 j := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨mem,e⟩ := Finset.mem_filter.mp hp
    obtain ⟨u,v,_,_⟩ := locate pos (ok p mem)
    unfold gap at e
    exact Finset.mem_Ico.mpr ⟨u,by unfold a;omega⟩
  have inj : Set.InjOn a U := by
    intro p hp q hq eq
    obtain ⟨i,e⟩ := Finset.mem_filter.mp hp
    obtain ⟨l,f⟩ := Finset.mem_filter.mp hq
    unfold gap at e f
    unfold a at eq
    obtain ⟨_,_,u,v⟩ := locate pos (ok p i)
    obtain ⟨_,_,w,z⟩ := locate pos (ok q l)
    rw [eq] at u
    rw [show (indices d c p).2=(indices d c q).2 by omega] at v
    exact Prod.ext (by omega) (by omega)
  have bound := Finset.card_le_card inside
  rw [Finset.card_image_of_injOn inj,Nat.card_Ico] at bound
  exact bound

def surcharge (n r g : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => surcharge n r g i+(i-1)*(cell n r i-cell n r g)

/-- For a fixed gap j there are at most j-1 pairs straddling c.
Use the price at g for the long gaps and pay separately for the others. -/
theorem aggregate (pos : 0<d) (hist : ∀ p∈J,Inside n r d c p) (hg : 0<g) :
    (∑ p∈J,cell n r (gap d c p))≤J.card*cell n r g+surcharge n r g g := by
  let f := fun p => cell n r (gap d c p)-cell n r g
  have total (i : ℕ) : ∑ p∈J.filter (fun p => gap d c p < i),f p≤surcharge n r g i := by
    induction i with
    | zero => simp [surcharge]
    | succ i ih =>
      have eq : J.filter (fun p => gap d c p < i+1)=
          (J.filter fun p => gap d c p < i)∪(J.filter fun p => gap d c p=i) := by
        ext p
        simp only [Finset.mem_union,Finset.mem_filter]
        by_cases hp : p∈J <;> simp [hp]
        omega
      have ds : Disjoint (J.filter fun p => gap d c p < i) (J.filter fun p => gap d c p=i) := by
        refine Finset.disjoint_left.mpr fun p a b => ?_
        exact (Finset.mem_filter.mp a).2.ne (Finset.mem_filter.mp b).2
      rw [eq,Finset.sum_union ds,surcharge]
      apply Nat.add_le_add ih
      refine le_trans (Finset.sum_le_sum (g:=fun _ => cell n r i-cell n r g) ?_) ?_
      · intro p hp
        unfold f
        rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (count pos hist i)
  have le (p) (_hp : p∈J) :
      cell n r (gap d c p)≤cell n r g+if gap d c p<g then f p else 0 := by
    unfold f
    split
    · omega
    rename_i ge
    have : (n-2*r-1)/gap d c p≤(n-2*r-1)/g := Nat.div_le_div_left (le_of_not_gt ge) hg
    unfold cell
    omega
  have up := Finset.sum_le_sum le
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter] at up
  exact up.trans (Nat.add_le_add_left (total g) _)

theorem charge {K : Finset ℤ} {x : ℤ} {T : Finset ℤ}
    (hi : n≤399) (size : 2*r<n)
    (law : Legal (Ground n) F) (cut : Cut n F m x T) (cov : Covered n r F)
    (pos : 0<d) (sub : K⊆Ground n) (ok : ∀ p∈J,Inside n r d c p)
    (holes : ∀ S∈F,¬(S∩K).Nonempty → ∃ p∈J,Clamped d p S) (hg : 0<g) :
    mass F+K.card.choose 2*m≤K.card*hitFee n m+J.card*cell n r g+surcharge n r g g := by
  let hit := fun S : Finset ℤ => (S∩K).Nonempty
  let R := F.filter fun S => ¬hit S
  have mid : mass (F.filter hit)+K.card.choose 2*m≤K.card*hitFee n m := by
    have next (x) (hx : x∈K) : ∃ V⊆Ground n,x∉V ∧ V.card≤m ∧
        ∀ S∈F.filter hit,(S∩V).Nonempty := by
        obtain ⟨V,hv,skip,small⟩ := cut.crooked x (sub hx)
        have mem := (Finset.mem_filter.mp hv).1
        refine ⟨V,law.1 V mem,skip,small,?_⟩
        intro S hs
        obtain ⟨i,t⟩ := Finset.mem_filter.mp hs
        have ne : S.Nonempty := t.mono Finset.inter_subset_left
        have vt := meets_of_mem law i ne V mem
        rwa [Finset.inter_comm]
    have all : ∀ S∈F.filter hit,(S∩K).Nonempty := fun _ h => (Finset.mem_filter.mp h).2
    rw [hitFee,ite_eq_left (show n≤469 by omega)]
    exact GradeFlow.double law (Finset.filter_subset hit F) (by omega) sub all next
  let marker := Clamped d
  have cap (p) (hp : p∈J) : mass (R.filter (marker p))≤cell n r (gap d c p) :=
    pair hi size law cov pos (ok p hp) ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _)) (fun _ h => (Finset.mem_filter.mp h).2)
  have rest : mass R≤J.card*cell n r g+surcharge n r g g := by
    have up := (Finset.sum_le_sum cap).trans (aggregate pos ok hg)
    refine le_trans ?_ up
    unfold mass
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun S hs => ?_
    obtain ⟨i,h⟩ := Finset.mem_filter.mp hs
    obtain ⟨p,hp,ok⟩ := holes _ i h
    exact le_trans (le_of_eq (ite_eq_left (show marker p S from ok)).symm)
      (Finset.single_le_sum (f:=fun t => if marker t S then min 5 (Defect S) else 0)
        (fun _ _ => Nat.zero_le _) hp)
  unfold mass at *
  rw [←Finset.sum_filter_add_sum_filter_not F hit,add_right_comm]
  rw [Nat.add_assoc (K.card*hitFee n m)]
  exact Nat.add_le_add mid rest

end JSP233.GradeCorner
