module

public import Erdos272.Counting.N19016.SmallOmitters
public import Erdos272.Capacity.N20258.UniformCardPool20258

@[expose] public section
namespace JSP233.ShortLayer
open StarCompletion PrivatePairExistence APCount41 APClasses88404 PaddedSource20258
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- A fixed-length progression has at most r+1 possible starts at its step.
Only steps at most (N-1)/r can support such a progression. -/
theorem progression_layer {N r : ℕ} {F : Finset (Finset ℤ)} (pos : 1 ≤ N) (hr : 0 < r)
    (legal : Legal (Ground N) F) :
    (F.filter (fun S => IsAP S ∧ S.card = r+1)).card ≤ (r+1)*((N-1)/r) := by
  let K := F.filter (fun S => IsAP S ∧ S.card = r+1)
  have fiber (d : ℕ) : (K.filter (fun S => Step S = d)) ⊆ ((StepAP F d).filter (fun S => S.card = r+1)) := by
    intro S hs
    obtain ⟨mem,step⟩ := Finset.mem_filter.mp hs
    obtain ⟨inside,ap,size⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨inside,ap,by omega,step⟩,size⟩
  have bound (d : ℕ) (hd : 0 < d) := (Finset.card_le_card (fiber d)).trans
    (ProgressionTail20258.actual_length pos hd legal)
  have maps (S : Finset ℤ) (hs : S ∈ K) : Step S ∈ Finset.Icc 1 ((N-1)/r) := by
    have hd := (actual_step (Finset.mem_filter.mp hs).2.1).1
    have used : 0 < (K.filter (fun U => Step U = Step S)).card :=
      Finset.card_pos.mpr ⟨S,Finset.mem_filter.mpr ⟨hs,rfl⟩⟩
    have cost := bound (Step S) hd
    unfold ProgressionLengths20258.starts at cost
    have fits : r ≤ (N-1)/Step S := by omega
    exact Finset.mem_Icc.mpr ⟨hd,(Nat.le_div_iff_mul_le hr).mpr
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp fits)⟩
  calc
    K.card = _ := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _d ∈ Finset.Icc 1 ((N-1)/r), (r+1) := Finset.sum_le_sum (fun d hd =>
      (bound d (Finset.mem_Icc.mp hd).1).trans (min_le_left ..))
    _ = _ := by simp [Nat.mul_comm]

/-- Remove only the 41-point progressions. Every crooked member still supplies
at least 488 triples to the joint estimate on the remaining family. -/
theorem count {N : ℕ} {F : Finset (Finset ℤ)} (lo : 1201 ≤ N) (hi : N ≤ 19201)
    (legal : Legal (Ground N) F) (large : ∀ S ∈ F, 41 ≤ S.card) :
    let n : ℝ := (N : ℝ)-1
    (F.card : ℝ) ≤ (411251/1000000 : ℝ)*n^2-6*n+7000+(41/40 : ℝ)*n+
      (1-488/16000 : ℝ)*(CrookedMembers F).card := by
  let short := fun S : Finset ℤ => IsAP S ∧ S.card = 41
  let G := F.filter (fun S => ¬short S)
  let n : ℝ := (N : ℝ)-1
  have sub : G ⊆ F := Finset.filter_subset _ _
  have good : Legal (Ground N) G := ⟨fun S hs => legal.1 S (sub hs),
    fun S hs T ht => legal.2 S (sub hs) T (sub ht)⟩
  have same : CrookedMembers G = CrookedMembers F := by
    ext S
    simp only [CrookedMembers,G,short,Finset.mem_filter]
    tauto
  have joint := LongShadow20258.actual lo (by omega) good (by
    intro S hs ap
    have sz := large S (sub hs)
    have h := (Finset.mem_filter.mp hs).2
    exact Nat.lt_of_le_of_ne sz (fun eq => h ⟨ap,eq.symm⟩))
  change ((G.filter IsAP).card : ℝ)+6*(1/(5*n))*mass G ≤ (411251/1000000 : ℝ)*n^2-6*n+7000 at joint
  have hsub : CrookedMembers G ⊆ G := Finset.filter_subset _ _
  have spent := (UniformCardPool20258.unit_mass (s:=41) (h:=488) (by omega) good
    (Finset.Subset.refl _) (by decide) (by decide) (fun S hs => large S (sub (hsub hs)))
    (by decide +kernel)).trans (UniformCardPool20258.mass_mono hsub)
  have lower : (1201 : ℝ) ≤ N := by exact_mod_cast lo
  have upper : (N : ℝ) ≤ 19201 := by exact_mod_cast hi
  have gain : (1/16000 : ℝ) ≤ 6*(1/(5*n)) := by
    rw [show 6*(1/(5*n))=6/(5*n) by ring]
    apply (le_div_iff₀ (by dsimp [n]; linarith only [lower] : 0 < 5*n)).mpr
    dsimp [n]; linarith only [upper]
  have weight := mul_le_mul_of_nonneg_right gain (show 0 ≤ mass G by unfold mass; positivity)
  have layer := progression_layer (r:=40) (by omega) (by decide) legal
  change (F.filter short).card ≤ 41*((N-1)/40) at layer
  have trunc := Nat.div_mul_le_self (N-1) 40
  have charge : 40*(F.filter short).card ≤ 41*(N-1) := by omega
  have cash : 40*((F.filter short).card : ℝ) ≤ 41*n := by
    have h : (40 : ℝ)*((F.filter short).card : ℝ) ≤ 41*((N-1 : ℕ) : ℝ) := by exact_mod_cast charge
    simpa only [n,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] using h
  have parts : ((F.filter short).card : ℝ)+G.card=F.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s:=F) short
  have rest : ((G.filter IsAP).card : ℝ)+(CrookedMembers G).card=G.card := by exact_mod_cast Finset.card_filter_add_card_filter_not (s:=G) IsAP
  rw [same] at spent rest
  change (488 : ℝ)*(CrookedMembers F).card ≤ mass G at spent
  change _ ≤ (411251/1000000 : ℝ)*n^2-6*n+7000+41/40*n+(1-488/16000)*(CrookedMembers F).card
  linear_combination joint + weight + spent / 16000 + cash / 40 - parts - rest

end
end JSP233.ShortLayer
