module

public import Erdos272.Graded.N318.GradeThirdPrices
import all Erdos272.Counting.N707.PrefixMass

@[expose] public section
namespace JSP233.GradeThird
open StarCompletion APGeometry APCount41 SourceBridge208 EdgeWindow
open ChainTrace (Fault)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open SpikeWeight (extra)
open FlankTrace

/-- Pass to distinct non-AP traces on the shared sites. This is the
reduction from ShortPair with the new accounting lemma all_traces. -/
theorem trace_mass {N g n : ℕ} (v : Rates) {A : Finset (Finset ℤ)} {x y : ℤ} {W : Finset ℤ}
    (legal : Legal (Ground N) A) (gap : y-x=(g:ℤ)) (gp : 0<g) (xl : 1≤x) (yr : y≤n) (small : W⊆Ground n) (xw : x∈W) (yw : y∈W)
    (left : ∀ S∈A,x∈S∩W) (right : ∀ S∈A,y∈S∩W)
    (same : ∀ S∈A,∀ T∈A,S≠T → S∩T⊆W)
    (shared : ∀ S∈A,∀ z∈S∩W,∃ T∈A,S≠T ∧ z∈T) :
    (∑ S∈A,min 3 (Defect (S∩W)))+2≤W.card+bill n g v := by
  classical
  let C := A.filter fun S => ¬IsAP (S∩W)
  let D := C.image fun S => S∩W
  have sub : C⊆A := Finset.filter_subset _ _
  have pair (S) (hs : S∈C) (T) (ht : T∈C) (ne : S≠T) : IsAP ((S∩W)∩(T∩W)) := by
    have inc := same S (sub hs) T (sub ht) ne
    have eq : (S∩W)∩(T∩W)=S∩T := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h =>
        have hw := inc (Finset.mem_inter.mpr h)
        ⟨⟨h.1,hw⟩,h.2,hw⟩⟩
    rw [eq]
    exact legal.2 S (sub hs) T (sub ht) ne
  have inj : Set.InjOn (fun S => S∩W) (C : Set (Finset ℤ)) := by
    intro S hs T ht eq
    by_contra ne
    have ap := pair S hs T ht ne
    change S∩W=T∩W at eq
    rw [←eq,Finset.inter_self] at ap
    exact (Finset.mem_filter.mp hs).2 ap
  have data (P) (hp : P∈D) : x∈P ∧ y∈P ∧ ¬IsAP P := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨left S (sub hs),right S (sub hs),(Finset.mem_filter.mp hs).2⟩
  have eq : (∑ S∈D,min 3 (Defect S))=∑ S∈A,min 3 (Defect (S∩W)) := by
    unfold D
    rw [Finset.sum_image inj]
    apply Finset.sum_subset sub
    intro S hs no
    have ap : IsAP (S∩W) := of_not_not (fun h => no (Finset.mem_filter.mpr ⟨hs,h⟩))
    have := AP_card_le_max ap (Finset.Subset.refl _)
    unfold Defect
    omega
  rw [←eq]
  have law (P) (hp : P∈D) (Q) (hq : Q∈D) (ne : P≠Q) : IsAP (P∩Q) := by
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hq
    exact pair S hs T ht (by rintro rfl; exact ne rfl)
  have supp (P) (hp : P∈D) : P⊆W := by
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.inter_subset_right
  apply all_traces gap gp xl yr small supp (fun S hs => (data S hs).1)
    (fun S hs => (data S hs).2.1) law xw yw v
  intro P hp z hz
  obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨T,ht,ne,tz⟩ := shared S (sub hs) z hz
  have xy (i : ℤ) (h : ∀ U∈A,i∈U∩W) : i∈S∩T :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (h S (sub hs))).1,(Finset.mem_inter.mp (h T ht)).1⟩
  have hx := xy x left
  have hy := xy y right
  have hit := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,tz⟩
  have inc : S∩T⊆S∩W := Finset.subset_inter Finset.inter_subset_left (same S (sub hs) T ht ne)
  obtain ⟨_,_,rep⟩ := actual_step (legal.2 S (sub hs) T ht ne)
  have div := apAt_dvd_sub rep hx hy
  rw [gap] at div
  exact ⟨Step (S∩T),⟨by exact_mod_cast div,fun w l u m => inc (fill rep hx hy w l u m)⟩,
    apAt_dvd_sub rep hx hit,fun w l u m => inc (fill rep hx hit w l u m)⟩

/-- The points skipped at earlier hits are absent from the private
sites and from the shared trace. Deduct the entire skipped set. -/
theorem pair_mass {N : ℕ} {A : Finset (Finset ℤ)} {x y : ℤ}
    (legal : Legal (Ground N) A) (xy : x<y) (left : ∀ S∈A,x∈S) (right : ∀ S∈A,y∈S)
    (small : N≤338) {D : Finset ℤ} (inD : D⊆Ground N)
    (skip : ∀ S∈A,Disjoint S D) :
    (∑ S∈A,min 3 (Defect S))+D.card≤N+13+extra (y-x).toNat spikes := by
  classical
  have dh : D.card≤N := by simpa only [ground_card] using Finset.card_le_card inD
  by_cases nonempty : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.sum_empty]; omega
  obtain ⟨P,hP⟩ := nonempty
  have hx := (mem_ground N x).mp (legal.1 P hP (left P hP))
  have hy := (mem_ground N y).mp (legal.1 P hP (right P hP))
  let g := (y-x).toNat
  have gap : y-x=(g:ℤ) := by unfold g; omega
  have gp : 0<g := by omega
  by_cases two : 1<A.card
  swap
  · have h := Finset.sum_le_sum (s:=A) (fun S _ => min_le_left 3 (Defect S))
    rw [Finset.sum_const,smul_eq_mul] at h
    have t := Nat.mul_le_mul_right 3 (show A.card≤1 by omega)
    omega
  let W := (Ground N).filter fun z => ∃ S∈A,∃ T∈A,S≠T ∧ z∈S∩T
  have same (S) (hs : S∈A) (T) (ht : T∈A) (ne : S≠T) : S∩T⊆W := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨legal.1 S hs (Finset.mem_inter.mp hz).1,S,hs,T,ht,ne,hz⟩
  have anchor (i : ℤ) (h : ∀ S∈A,i∈S) (S) (hs : S∈A) : i∈S∩W := by
    obtain ⟨T,ht,ne⟩ := Finset.exists_mem_ne two S
    exact Finset.mem_inter.mpr ⟨h S hs,same S hs T ht ne.symm (Finset.mem_inter.mpr ⟨h S hs,h T ht⟩)⟩
  have shared (S) (_ : S∈A) (z) (hz : z∈S∩W) : ∃ T∈A,S≠T ∧ z∈T := by
    obtain ⟨T,ht,U,hu,ne,h⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
    by_cases eq : S=T
    · exact ⟨U,hu,by rw [eq]; exact ne,(Finset.mem_inter.mp h).2⟩
    exact ⟨T,ht,eq,(Finset.mem_inter.mp h).1⟩
  have disj : Set.Pairwise (↑A) (fun S T => Disjoint (S\W) (T\W)) := by
    intro S hs T ht ne
    apply Finset.disjoint_left.mpr
    intro z hS hT
    exact (Finset.mem_sdiff.mp hS).2 (same S hs T ht ne
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hS).1,(Finset.mem_sdiff.mp hT).1⟩))
  have all (S) (hs : S∈A) : S⊆Ground N\D := fun _ hz =>
    Finset.mem_sdiff.mpr ⟨legal.1 S hs hz,Finset.disjoint_left.mp (skip S hs) hz⟩
  have inc : W⊆Ground N\D := by
    intro z hz
    obtain ⟨S,hs,T,_,_,hit⟩ := (Finset.mem_filter.mp hz).2
    exact all S hs (Finset.mem_inter.mp hit).1
  have outside : (∑ S∈A,(S\W).card)+W.card≤(Ground N\D).card := by
    have sub : A.biUnion (fun S => S\W)⊆(Ground N\D)\W := by
      intro z hz
      obtain ⟨S,hs,h⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_sdiff.mpr ⟨all S hs (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
    rw [←Finset.card_biUnion disj]
    exact (Nat.add_le_add_right (Finset.card_le_card sub) _).trans_eq
      (Finset.card_sdiff_add_card_eq_card inc)
  have whole := (Finset.card_sdiff_add_card_eq_card inD).trans (ground_card N)
  have point (S) (_ : S∈A) :
      min 3 (Defect S)≤(S\W).card+min 3 (Defect (S∩W)) := by
    have mx : MaxAPSize (S∩W)≤MaxAPSize S := by
      apply Finset.sup_le
      intro R h
      obtain ⟨inc,ap⟩ := Finset.mem_filter.mp h
      exact AP_card_le_max ap ((Finset.mem_powerset.mp inc).trans Finset.inter_subset_left)
    have size := Finset.card_sdiff_add_card_inter S W
    unfold Defect
    omega
  have cost := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib] at cost
  have ground : W⊆Ground 338 := by
    intro z hz
    have hz := (mem_ground N z).mp (Finset.mem_sdiff.mp (inc hz)).1
    exact (mem_ground _ _).mpr (by omega)
  have trace := trace_mass (rates g) legal gap gp (by omega) (by omega) ground
    (Finset.mem_inter.mp (anchor x left P hP)).2 (Finset.mem_inter.mp (anchor y right P hP)).2
    (anchor x left) (anchor y right) same shared
  have code := uniform gp (by omega)
  change _ ≤ N+13+extra g spikes
  omega

open PrefixMass (first both)

/-- Distances over half the ground length have only one possible sign.
Fold two pairs of these distances into opposite slots before summing. -/
theorem gap_total {Q : Finset ℤ} {N : ℕ} (x : ℤ) (hi : N≤338) (sub : Q⊆Ground N) :
    (∑ y∈Q,extra (y-x).natAbs spikes)≤30 := by
  let f (y : ℤ) := if (y-x).natAbs=270 then (if x<y then x-210 else x+210) else
    if (y-x).natAbs=330 then (if x<y then x-315 else x+315) else y
  have inj : Set.InjOn f ↑Q := by
    intro y hy z hz eq
    have h := (mem_ground N y).mp (sub hy)
    have k := (mem_ground N z).mp (sub hz)
    unfold f at eq
    split_ifs at eq <;> omega
  let s : List (ℕ × ℕ) := [(60,3),(210,6),(315,6)]
  have cap := both (Q.image f) x s
  rw [Finset.sum_image inj] at cap
  refine le_trans (Finset.sum_le_sum ?_) (cap.trans (show 2*(s.map Prod.snd).sum≤30 by unfold s; decide))
  intro y _
  by_cases far : (y-x).natAbs=270
  · have near : (f y-x).natAbs=210 := by unfold f; split_ifs <;> omega
    rw [far,near]
    unfold s
    decide
  by_cases big : (y-x).natAbs=330
  · have near : (f y-x).natAbs=315 := by unfold f; split_ifs <;> omega
    rw [big,near]
    unfold s
    decide
  simp [f,far,big,extra,s,spikes]

/-- All members containing x already miss X. Intersecting P with the
remaining ground lets both preceding lists be subtracted without overlap. -/
theorem second {N u : ℕ} {F A : Finset (Finset ℤ)} {x : ℤ} {P X : Finset ℤ}
    (law : Legal (Ground N) F) (inc : A⊆F) (hi : N≤338)
    (sub : P⊆Ground N) (miss : x∉P) (len : P.card≤u)
    (left : ∀ S∈A,x∈S) (meet : ∀ S∈A,(S∩P).Nonempty)
    (inside : X⊆Ground N) (avoid : ∀ S∈A,Disjoint S X) :
    (∑ S∈A,min 3 (Defect S))+X.card*u≤u*(N+2)+96 := by
  let Q := P\X
  have qsub : Q⊆P := Finset.sdiff_subset
  have qhit (S) (hs : S∈A) : (S∩Q).Nonempty := by
    obtain ⟨y,h⟩ := meet S hs
    obtain ⟨a,b⟩ := Finset.mem_inter.mp h
    exact ⟨y,Finset.mem_inter.mpr ⟨a,Finset.mem_sdiff.mpr ⟨b,Finset.disjoint_left.mp (avoid S hs) a⟩⟩⟩
  have lim : X.card≤N := by simpa only [ground_card] using Finset.card_le_card inside
  have total := first (h:=1) (fee:=fun y => N+13-X.card+extra (y-x).natAbs spikes)
      (f:=fun S => min 3 (Defect S)) qhit (by
    intro y hy Y ys _ C ca all skip
    have legal : Legal (Ground N) C := ⟨fun S h => law.1 S (inc (ca h)),
      fun S h T t => law.2 S (inc (ca h)) T (inc (ca t))⟩
    have lx : ∀ S∈C,x∈S := fun S h => left S (ca h)
    have ds : Disjoint Y X := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp (ys h)).2
    have sp := Finset.union_subset (ys.trans (qsub.trans sub)) inside
    have rest (S) (hs : S∈C) : Disjoint S (Y∪X) := Finset.disjoint_union_right.mpr
      ⟨skip S hs,avoid S (ca hs)⟩
    have xy : x≠y := fun e => miss (e.symm ▸ qsub hy)
    rcases lt_or_gt_of_ne xy with l|l
    · have bound := pair_mass legal l lx all hi sp rest
      rw [Finset.card_union_of_disjoint ds] at bound
      rw [show (y-x).natAbs=(y-x).toNat by omega]
      omega
    have bound := pair_mass legal l all lx hi sp rest
    rw [Finset.card_union_of_disjoint ds] at bound
    rw [show (y-x).natAbs=(x-y).toNat by omega]
    omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at total
  have bill := gap_total x hi (qsub.trans sub)
  have save : 11*Q.card ≤ Q.card.choose 2+66 := by
    have pr : 0≤((Q.card:ℤ)-11)*((Q.card:ℤ)-12) := by
      by_cases h : Q.card≤11
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have b : 23*Q.card≤Q.card*Q.card+132 := by
      exact_mod_cast (show 23*(Q.card:ℤ)≤(Q.card:ℤ)*Q.card+132 by linarith only [pr])
    rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]
    omega
  have q := Nat.mul_le_mul_right (N+2-X.card) ((Finset.card_le_card qsub).trans len)
  have eq : N+13-X.card=N+2-X.card+11 := by omega
  rw [eq,Nat.mul_add,Nat.mul_comm Q.card 11] at total
  have done := congrArg (fun a => u*a) (show N+2-X.card+X.card=N+2 by omega)
  rw [Nat.mul_add,Nat.mul_comm u X.card] at done
  omega

/-- Apply the same rule to the first transversal. The second
transversals can depend on the point being charged. -/
theorem double {N u : ℕ} {F A : Finset (Finset ℤ)} {P : Finset ℤ}
    (law : Legal (Ground N) F) (inc : A⊆F) (hi : N≤338)
    (sub : P⊆Ground N) (meet : ∀ S∈A,(S∩P).Nonempty)
    (secondaries : ∀ x∈P,∃ Q⊆Ground N,x∉Q ∧ Q.card≤u ∧ ∀ S∈A,(S∩Q).Nonempty) :
    (∑ S∈A,min 3 (Defect S))+P.card.choose 2*u ≤ P.card*(u*(N+2)+96) := by
  have h := first (f:=fun S => min 3 (Defect S)) (h:=u) (fee:=fun _ => u*(N+2)+96) meet (by
    intro x hx X xs _ C ca left skip
    obtain ⟨Q,qsub,miss,len,hit⟩ := secondaries x hx
    exact second law (ca.trans inc) hi qsub miss len left (fun S hs => hit S (ca hs))
      (xs.trans sub) skip)
  simpa only [Finset.sum_const,smul_eq_mul] using h

end
end JSP233.GradeThird
