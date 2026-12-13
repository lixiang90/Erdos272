module

public import Erdos272.Arithmetic.N800.TransferHyperbola

@[expose] public section
namespace JSP233.TransferLeft
open StarCompletion APGeometry LongTerminal35 RestrictedWitness44 PreparedWitness48
open WitnessInterval43 PrivatePairExistence NoHigh208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem witness {S : Finset ℤ} {c p : ℤ}
    (hc : c ∈ S) (hp : p ∈ S) (hcp : c < p) (hbad : ¬IsAP S)
    (hcover : AllCovered S c p) (hAP : IsAP (Trace S c p)) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : ℤ, IntrinsicPair c S {c + (d : ℤ), z} ∧
      d ∣ Distance c z ∧ Segment c p d ⊆ S := by
  obtain ⟨d, hd, hdd, hT, hgrid⟩ := actual_AP_trace_forces_grid hc hp (by omega) hcover hAP
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hD : (d : ℤ) ≤ p - c := by
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega : p - c ≠ 0)) hdd
    have hhZ : (d : ℤ) ≤ (Distance c p : ℤ) := by exact_mod_cast hh
    simpa only [Distance, Int.natAbs_of_nonneg (by omega : 0 ≤ p - c)] using hhZ
  have hcT : c ∈ Trace S c p := Finset.mem_inter.mpr ⟨hc,
    Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩⟩
  have hpT : p ∈ Trace S c p := Finset.mem_inter.mpr ⟨hp,
    Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩
  have hseg : c + (d : ℤ) ∈ Segment c p d := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, by simp⟩
    · rw [min_eq_left hcp.le]; omega
    · rw [max_eq_right hcp.le]; omega
  have ha : c + (d : ℤ) ∈ S :=
    (Finset.mem_inter.mp (actual_segment_subset_AP hT hcT hpT hseg)).1
  have hnear : ∀ y ∈ S, c < y → c + (d : ℤ) ≤ y := by
    intro y hy hcy
    have hh := Int.le_of_dvd (by omega : 0 < y - c)
      ((nat_divides_distance_iff d c y).mp (hgrid y hy))
    omega
  obtain ⟨z, hz⟩ := actual_right_neighbor_witness hc hbad ha (by omega) hnear
  exact ⟨d, hd, z, hz, hgrid z (hz.2.2.1 (by simp)),
    (actual_segment_subset_AP hT hcT hpT).trans Finset.inter_subset_left⟩

/-- Every private witness on an arithmetic trace has a left endpoint z.
Its distance from the root is a proper multiple of the trace step. -/
private theorem locate {c L p z : ℤ} {S : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (cl : c<L) (lp : L≤p) (hc : c∈S) (hz : IntrinsicPair c S {c+↑d,z})
    (div : d∣Distance c z) (seg : Segment c p d⊆S) (low : NoHighAt S c L) :
    z<c ∧ (d:ℤ)<c-z := by
  have zl := low _ hz z (by simp)
  have dl := low _ hz (c+↑d) (by simp)
  have dz := (nat_divides_distance_iff d c z).mp div
  have left : z<c := by
    by_contra! h
    apply hz.2.2.2
    refine ⟨Segment c p d,segment_isAP _ _ hd,?_,seg⟩
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Segment,Finset.mem_filter,Finset.mem_Icc,
      min_eq_left (cl.le.trans lp),max_eq_right (cl.le.trans lp)]
    exact ⟨⟨⟨le_rfl,by omega⟩,by simp⟩,⟨⟨by omega,by omega⟩,by simp⟩,⟨by omega,by omega⟩,dz⟩
  have dz' : (d:ℤ)∣c-z := by rw [←neg_sub];exact dvd_neg.mpr dz
  have le := Int.le_of_dvd (sub_pos.mpr left) dz'
  refine ⟨left,lt_of_le_of_ne le ?_⟩
  intro eq
  apply hz.2.2.2
  let T := insert c ({c+↑d,z} : Finset ℤ)
  refine ⟨T,?_,Finset.Subset.refl _,Finset.insert_subset_iff.mpr ⟨hc,hz.2.2.1⟩⟩
  refine ⟨(d:ℤ),c,by omega,z,c+↑d,?_,Finset.mem_insert_self ..⟩
  intro x
  simp only [T,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨by omega,by omega,by simp⟩
    · exact ⟨by omega,le_rfl,by simp⟩
    · exact ⟨le_rfl,by omega,dz⟩
  rintro ⟨a,b,h⟩
  rcases lt_trichotomy x c with lt|e|gt
  · have t := Int.le_of_dvd (sub_pos.mpr lt)
      (show (d:ℤ)∣c-x by rw [←neg_sub]; exact dvd_neg.mpr h)
    omega
  · exact Or.inl e
  · have := Int.le_of_dvd (sub_pos.mpr gt) h
    omega

def Code (S : Finset ℤ) (c L : ℕ) (u : ℕ × ℕ) : Prop :=
  ∃ (z : ℤ) (d i : ℕ), z+↑(u.1*(2*u.2-1))=(c:ℤ) ∧ d=2^i*(2*u.2-1) ∧
    IntrinsicPair (c:ℤ) S {(c:ℤ)+(d:ℤ),z} ∧ (∀ e : ℕ,d∣e → (c:ℤ)+e<L → (c:ℤ)+e∈S)

private theorem assign {N c L : ℕ} {p : ℤ} {S : Finset ℤ}
    (sub : S⊆Ground N) (cl : c<L) (lp : (L:ℤ)≤p) (hc : (c:ℤ)∈S) (hp : p∈S)
    (bad : ¬IsAP S) (cov : AllCovered S c p) (ap : IsAP (Trace S c p)) (low : NoHighAt S c L) :
    ∃ u∈labels c, Code S c L u := by
  obtain ⟨d,hd,z,hz,div,seg⟩ := witness hc hp (by omega) bad cov ap
  obtain ⟨left,lt⟩ := locate hd (by omega) lp hc hz div seg low
  have z1 := (mem_ground N _).mp (sub (hz.2.2.1 (by simp : z∈({(c:ℤ)+↑d,z} : Finset ℤ))))
  obtain ⟨i,h,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 2 (by decide)
  have hpos : 0<h := Nat.pos_of_dvd_of_pos (show h∣d by rw [eq];exact dvd_mul_left _ _) hd
  have hd' : h∣d := by rw [eq];exact dvd_mul_left _ _
  obtain ⟨k,hk⟩ := hd'.trans div
  have fix : (c:ℤ)-z=↑(h*k) := by
    rw [←hk]
    simp [Distance,abs_of_nonpos (by omega : (z:ℤ)-c≤0)]
  have hh := Nat.le_of_dvd hd hd'
  have kp : 2≤k := by
    by_contra! a
    interval_cases k <;> simp at fix <;> omega
  have cap : h*k≤c := by omega
  have ku := (Nat.le_of_dvd (Nat.mul_pos hpos (by omega : 0<k)) (dvd_mul_left k h)).trans cap
  let r := (h+1)/2
  have hr : 2*r-1=h := by unfold r; omega
  refine ⟨(k,r),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨kp,ku⟩,
    Finset.mem_Icc.mpr ?_⟩,?_⟩,z,d,i,?_,?_,hz,?_⟩
  · have hl := (Nat.le_of_dvd (Nat.mul_pos hpos (by omega : 0<k)) (dvd_mul_right h k)).trans cap
    change 1≤r ∧ r≤c
    omega
  · change k*(2*r-1)≤c
    rwa [hr,Nat.mul_comm]
  · change z+↑(k*(2*r-1))=(c:ℤ)
    rw [hr,Nat.mul_comm]
    omega
  · change d=2^i*(2*r-1)
    rwa [hr]
  intro e he bound
  apply seg
  apply Finset.mem_filter.mpr
  rw [show (c:ℤ)+e-c=e by omega]
  exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by exact_mod_cast he⟩

/-- The smaller step fills the neighbour needed by the larger step.
Two codes with the same odd part and distance must agree. -/
private theorem unique {N c L : ℕ} {G : Finset (Finset ℤ)} {S T : Finset ℤ} {u : ℕ × ℕ}
    (law : Legal (Ground N) G) (s : S∈G) (t : T∈G) (cs : (c:ℤ)∈S) (ct : (c:ℤ)∈T)
    (a : NoHighAt S c L) (b : NoHighAt T c L) (left : Code S c L u) (right : Code T c L u) :
    S=T := by
  obtain ⟨z,d,i,p,di,m,f⟩ := left
  obtain ⟨y,e,j,q,ej,r,g⟩ := right
  have eq : y=z := by omega
  subst y
  rcases le_total i j with le|le
  · have dv : d∣e := by rw [di,ej]; exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 le) _
    exact (actual_intrinsic_member_eq law t s ct cs r
      (Finset.insert_subset_iff.mpr ⟨f e dv (b _ r _ (by simp)),Finset.singleton_subset_iff.mpr
        (m.2.2.1 (by simp))⟩)).symm
  have dv : e∣d := by rw [di,ej]; exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 le) _
  exact actual_intrinsic_member_eq law s t cs ct m
    (Finset.insert_subset_iff.mpr ⟨g d dv (a _ m _ (by simp)),Finset.singleton_subset_iff.mpr
      (r.2.2.1 (by simp))⟩)

theorem bound {N c L : ℕ} {F : Finset (Finset ℤ)} {P : Finset ℤ}
    (law : Legal (Ground N) F) (root : ∀ S∈F,¬IsAP S → (c:ℤ)∈S)
    (member : P∈F) (miss : (c:ℤ)∉P) (lower : ∀ z∈P,(L:ℤ)≤z) (cl : c<L) (cap : L≤680) :
    ((Failure F c L).card : ℝ) ≤ 5*((L:ℝ)-c)+(320/100)*c+15 := by
  let A := APFailure F (c:ℤ) L
  have sub : A⊆Failure F c L := Finset.filter_subset _ _
  have inc := sub.trans (failure_subset F c L)
  have bad (S) (hs : S∈A) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (sub hs)).1).2
  have through (S) (hs : S∈A) := root S (inc hs) (bad S hs)
  have low (S) (hs : S∈A) := failure_no_high (sub hs)
  have each (S) (hs : S∈A) : ∃ u∈labels c, Code S c L u := by
    have mem := firstHigh_spec (failure_has_high law root member miss lower (sub hs))
    exact assign (law.1 S (inc hs)) cl mem.2.1 (through S hs) mem.1 (bad S hs)
      (failure_all_covered law root member miss lower (by omega) (sub hs)) (Finset.mem_filter.mp hs).2 (low S hs)
  choose! f hf pf using each
  have size : A.card≤(labels c).card :=
    Finset.card_le_card_of_injOn f (fun S hs => hf S hs) (by
      intro S hs T ht e
      exact unique law (inc hs) (inc ht) (through S hs) (through T ht) (low S hs) (low T ht)
        (pf S hs) (e.symm ▸ pf T ht))
  have cr := actual_failure_crooked_count law root member miss lower (by omega)
  have all := failure_partition F (c:ℤ) L
  have step := label_count (c:=c) (by omega)
  have nat : 100*(Failure F (c:ℤ) L).card ≤
      100*(TerminalCodes ((L:ℤ)-c).toNat).card + 320*c + 1500 := by unfold A at size;omega
  have h : (100:ℝ)*(Failure F (c:ℤ) L).card ≤
      100*(TerminalCodes ((L:ℤ)-c).toNat).card + 320*c + 1500 := by exact_mod_cast nat
  have t := NoHighTerminalResource208.actual_terminal_five (((L:ℤ)-c).toNat)
  rw [show ((L:ℤ)-c).toNat=L-c by omega] at t h
  rw [Nat.cast_sub cl.le] at t
  linarith only [t,h]

#print axioms bound
end
end JSP233.TransferLeft
