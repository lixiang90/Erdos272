module

public import Erdos272.Global.N20258.FortyFourFamily20258

@[expose] public section
namespace JSP233.SmallOmitters
open StarCompletion PrivatePairExistence APClasses88404 IntrinsicTriples208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

private theorem ray {a b c t n : ℝ} (start : t ≤ n) (ha : 0 ≤ a)
    (slope : 0 ≤ 2*a*t+b) (value : 0 ≤ a*t^2+b*t+c) : 0 ≤ a*n^2+b*n+c := by
  nlinarith only [value, mul_nonneg slope (sub_nonneg.mpr start),
    mul_nonneg ha (sq_nonneg (n-t))]

/-- A joint price for every crooked member, once every member has size at least 42. -/
private theorem long {N U : ℕ} {F : Finset (Finset ℤ)}
    (lo : 1201 ≤ N) (hi : N ≤ 2^15) (legal : Legal (Ground N) F)
    (large : ∀ S ∈ F, 42 ≤ S.card) (cap : (CrookedMembers F).card ≤ U*(N-2))
    (budget : 0 ≤ (88749/1000000 : ℝ)*((N : ℝ)-1)^2+
      (13/2-(U : ℝ))*((N : ℝ)-1)+(2676/5)*(U : ℝ)-7000) : F.card ≤ B N := by
  let n : ℝ := (N : ℝ)-1
  let g : ℝ := 1/(5*n)
  let H := CrookedMembers F
  let M : ℝ := ∑ S ∈ F, ((Pool S).card : ℝ)
  have nlo : (1200 : ℝ) ≤ n := by
    have h : (1201 : ℝ) ≤ N := by exact_mod_cast lo
    dsimp [n]; linarith only [h]
  have np : 0 < n := by linarith only [nlo]
  have scale : g*(5*n)=1 := by dsimp [g]; field_simp
  have sub : H ⊆ F := Finset.filter_subset _ _
  have spent : 446*(H.card : ℝ) ≤ M := calc
    _ = ∑ _S ∈ H, (446 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ S ∈ H, ((Pool S).card : ℝ) := Finset.sum_le_sum (fun S hs => by
      exact_mod_cast FortyTwoPool20258.member (by omega : N ≤ 2^18) (legal.1 S (sub hs))
        (Finset.mem_filter.mp hs).2 (large S (sub hs)))
    _ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have joint := LongShadow20258.actual lo hi legal (fun S hs _ => large S hs)
  change ((F.filter IsAP).card : ℝ)+6*g*M ≤ (411251/1000000 : ℝ)*n^2-6*n+7000 at joint
  have cost := mul_le_mul_of_nonneg_left spent (by dsimp [g]; positivity : 0 ≤ 6*g)
  have hcap : (H.card : ℝ) ≤ (U : ℝ)*n := by
    have h : (H.card : ℝ) ≤ ((U*(N-2) : ℕ) : ℝ) := by exact_mod_cast cap
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ N)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by dsimp [n]; norm_num; linarith) (Nat.cast_nonneg U))
  have wpos : 0 ≤ 1-2676*g := by
    have h : 2676/(5*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [nlo])
    dsimp only [g]; linarith only [h,show (2676 : ℝ)*(1/(5*n))=2676/(5*n) by ring]
  have rem := mul_le_mul_of_nonneg_left hcap wpos
  have split : ((F.filter IsAP).card : ℝ)+(H.card : ℝ)=F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) IsAP
  have cash := congrArg (fun x : ℝ => (U : ℝ)*x) scale
  change 0 ≤ (88749/1000000 : ℝ)*n^2+(13/2-(U : ℝ))*n+(2676/5)*(U : ℝ)-7000 at budget
  have two : (F.card : ℝ) ≤ (N.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    change (F.card : ℝ) ≤ (N : ℝ)*((N : ℝ)-1)/2
    have hn : (N : ℝ)=n+1 := by dsimp [n]; ring
    rw [hn]
    nlinarith only [joint,cost,rem,split,cash,budget]
  have h : F.card ≤ N.choose 2 := by exact_mod_cast two
  unfold B; omega

/-- When the minimum is 41, pricing the APs by length alone suffices. -/
private theorem middle {N U : ℕ} {F : Finset (Finset ℤ)}
    (lo : 2 ≤ N) (hi : N ≤ 2^15) (legal : Legal (Ground N) F)
    (large : ∀ S ∈ F, 41 ≤ S.card) (cap : (CrookedMembers F).card ≤ U*(N-2))
    (budget : 0 ≤ (71/800 : ℝ)*((N : ℝ)-1)^2+(8-(U : ℝ))*((N : ℝ)-1)+(U : ℝ)-820) :
    F.card ≤ B N := by
  have part := ProgressionPartition20258.actual_AP_partition (N := N) (k := 40)
    (by omega : 1 ≤ N) legal ∅ (by simp) (fun d _ S hs => large S (APClasses88404.subset F d hs))
  simp only [Finset.sum_empty,Nat.add_zero] at part
  have ap : ((F.filter IsAP).card : ℝ) ≤ 1+(ProgressionPartition20258.offTail (N-1) 40 ∅ : ℕ) := by
    exact_mod_cast part
  have tail := LengthTailBound20258.forty (show N-1 < 2^16 by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one] at tail
  have h : ((CrookedMembers F).card : ℝ) ≤ ((U*(N-2) : ℕ) : ℝ) := by exact_mod_cast cap
  rw [Nat.cast_mul,Nat.cast_sub lo,Nat.cast_ofNat] at h
  have split : ((F.filter IsAP).card : ℝ)+(CrookedMembers F).card=F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) IsAP
  have two : (F.card : ℝ) ≤ (N.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]; nlinarith only [budget,ap,tail,h,split]
  have h' : F.card ≤ N.choose 2 := by exact_mod_cast two
  unfold B; omega

private theorem by_size {N m : ℕ} {F : Finset (Finset ℤ)}
    (lo : 1201 ≤ N) (hi : N ≤ 2^15) (room : m+1 ≤ N) (legal : Legal (Ground N) F)
    (covers : ∀ x ∈ Ground N, ∃ T ∈ CrookedMembers F, x ∉ T ∧ T.card ≤ m)
    (short : 5000*((m-1)*40+17) ≤ 443*N)
    (mid : 0 ≤ (71/800 : ℝ)*((N : ℝ)-1)^2+(8-(((m-1)*41+1 : ℕ) : ℝ))*((N : ℝ)-1)+
      (((m-1)*41+1 : ℕ) : ℝ)-820)
    (tall : 0 ≤ (88749/1000000 : ℝ)*((N : ℝ)-1)^2+(13/2-(((m-1)*m+1 : ℕ) : ℝ))*((N : ℝ)-1)+
      (2676/5)*(((m-1)*m+1 : ℕ) : ℝ)-7000) : F.card ≤ B N := by
  by_cases small : ∃ S ∈ F, S.card ≤ 40
  · obtain ⟨S,hs,sz⟩ := small
    exact FortyFourFamily20258.of_member (by omega) room legal hs covers
      ((Nat.mul_le_mul_left 5000 (Nat.add_le_add_right (Nat.mul_le_mul_left (m-1) sz) 17)).trans short)
  have all41 (S : Finset ℤ) (hs : S ∈ F) : 41 ≤ S.card := by
    by_contra! h; exact small ⟨S,hs,by omega⟩
  have bound (S : Finset ℤ) (hs : S ∈ F) : (CrookedMembers F).card ≤ ((m-1)*S.card+1)*(N-2) :=
    TwoTransversals20258.actual_member (by omega) room legal hs
      (Finset.card_pos.mp (by have := all41 S hs; omega)) covers
  by_cases at41 : ∃ S ∈ F, S.card=41
  · obtain ⟨S,hs,sz⟩ := at41
    exact middle (by omega) hi legal all41 (by simpa only [sz] using bound S hs) mid
  have all42 (S : Finset ℤ) (hs : S ∈ F) : 42 ≤ S.card := by
    have := all41 S hs
    by_contra! h; exact at41 ⟨S,hs,by omega⟩
  obtain ⟨T,hT,_,sz⟩ := covers 1 ((mem_ground N 1).mpr ⟨le_rfl,by omega⟩)
  exact long lo hi legal all42 ((bound T (Finset.mem_filter.mp hT).1).trans
    (Nat.mul_le_mul_right (N-2) (Nat.add_le_add_right (Nat.mul_le_mul_left (m-1) sz) 1))) tall

/-- The argument uses only an omitter at each site. No first-cut hypotheses or fee tables. -/
theorem cover42 {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18863 ≤ N) (legal : Legal (Ground N) F)
    (covers : ∀ x ∈ Ground N, ∃ T ∈ CrookedMembers F, x ∉ T ∧ T.card ≤ 42) : F.card ≤ B N := by
  by_cases hi : 20258 ≤ N
  · exact FortyFourFamily20258.actual hi legal (fun x hx => by
      obtain ⟨T,hT,hx',ht⟩ := covers x hx; exact ⟨T,hT,hx',by omega⟩)
  have lower : (18863 : ℝ) ≤ N := by exact_mod_cast lo
  have start : (18862 : ℝ) ≤ (N : ℝ)-1 := by linarith only [lower]
  apply by_size (by omega) (by omega) (by omega) legal covers (by omega)
  · rw [add_sub_assoc]; apply ray start <;> norm_num
  · rw [add_sub_assoc]; apply ray start <;> norm_num

theorem cover43 {N : ℕ} {F : Finset (Finset ℤ)} (lo : 19741 ≤ N) (legal : Legal (Ground N) F)
    (covers : ∀ x ∈ Ground N, ∃ T ∈ CrookedMembers F, x ∉ T ∧ T.card ≤ 43) : F.card ≤ B N := by
  by_cases hi : 20258 ≤ N
  · exact FortyFourFamily20258.actual hi legal (fun x hx => by
      obtain ⟨T,hT,hx',ht⟩ := covers x hx; exact ⟨T,hT,hx',by omega⟩)
  have lower : (19741 : ℝ) ≤ N := by exact_mod_cast lo
  have start : (19740 : ℝ) ≤ (N : ℝ)-1 := by linarith only [lower]
  apply by_size (by omega) (by omega) (by omega) legal covers (by omega)
  · rw [add_sub_assoc]; apply ray start <;> norm_num
  · rw [add_sub_assoc]; apply ray start <;> norm_num

#print axioms cover42
#print axioms cover43
end
end JSP233.SmallOmitters
