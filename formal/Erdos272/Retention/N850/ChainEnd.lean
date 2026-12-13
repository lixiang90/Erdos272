module

public import Erdos272.Counting.EndpointAP208
public import Erdos272.Global.PreparedClasses50
public import Erdos272.Resources.ActualPreparation208
public import Erdos272.Arithmetic.N1600.SpikeSigma
public import Erdos272.Retention.N900.ReachExterior

@[expose] public section
namespace JSP233.ChainEnd
open StarCompletion APGeometry APCount41 APPrepare49 PreparedWitness48 PreparedClasses50
open LongTerminal35 WitnessInterval43 PrivatePairExistence DenseDeletion40 EndpointAP208
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem nonunit {t h : ℕ} {D : Finset ℕ} (ht : h≤t)
    (rangeD : D⊆Finset.Icc 2 t)
    {F : Finset (Finset ℤ)} {q : ℤ} (miss : ∀ S∈F, ¬Step S=1)
    (hAP : ∀ S ∈ F, IsAP S) (hsize : ∀ S ∈ F, 4 ≤ S.card)
    (hend : ∀ S ∈ F, Low S = q)
    (hspan : ∀ S ∈ F, High S - Low S ≤ (t : ℤ))
    (blocked : ∀ S∈F, Step S∈D → h<Step S*(S.card-1)) :
    F.card+t+(∑ d∈D,(h/d-2)) ≤ EndpointCount t+2 := by
  let X := {S // S ∈ F}
  let f (S : X) : Σ _ : ℕ, ℕ := ⟨Step S.val, S.val.card - 1⟩
  have hne : ∀ S ∈ F, S.Nonempty := fun S hS =>
    Finset.card_pos.mp (by have hh := hsize S hS; omega)
  have hdata : ∀ S ∈ F, 0 < Step S ∧
      Step S * (S.card - 1) ≤ t := by
    intro S hS
    obtain ⟨hd, p, hp⟩ := actual_step (hAP S hS)
    have hs : High S - Low S = (Step S : ℤ) * ((S.card : ℤ) - 1) := by
      simpa only [High, Low, dite_eq_left (hne S hS)] using apAt_span_eq hp (hne S hS)
    have hm : ((Step S * (S.card - 1) : ℕ) : ℤ) ≤ t := by
      rw [Nat.cast_mul, Nat.cast_sub (by have hh := hsize S hS; omega : 1 ≤ S.card),
        Nat.cast_one]
      rw [← hs]
      exact hspan S hS
    exact ⟨hd, by exact_mod_cast hm⟩
  let one : ℕ → Σ _ : ℕ, ℕ := fun k => ⟨1,k⟩
  let A := (Finset.Icc 3 t).image one
  let B := D.sigma (fun d => Finset.Icc 3 (h/d))
  have hmaps : Set.MapsTo f (Finset.univ : Finset X) (EndpointParameters t \ (A ∪ B) : Finset _) := by
    intro S _hS
    have hd := (hdata S.val S.property).1
    have hm := (hdata S.val S.property).2
    have hk : 3 ≤ S.val.card - 1 := by have hh := hsize S.val S.property; omega
    have hdle : Step S.val ≤ t := by
      have hh := Nat.mul_le_mul_left (Step S.val) (show 1 ≤ S.val.card - 1 by omega)
      simp only [Nat.mul_one] at hh
      exact hh.trans hm
    have hkle : S.val.card - 1 ≤ t / Step S.val :=
      (Nat.le_div_iff_mul_le hd).mpr (by simpa only [Nat.mul_comm] using hm)
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd, hdle⟩, Finset.mem_Icc.mpr ⟨hk, hkle⟩⟩
    · intro hit
      rcases Finset.mem_union.mp hit with hit|hit
      · obtain ⟨k,_,e⟩ := Finset.mem_image.mp hit
        exact miss S.val S.property (congrArg Sigma.fst e.symm)
      obtain ⟨md,le⟩ := Finset.mem_sigma.mp hit
      have small := (Nat.le_div_iff_mul_le hd).mp (Finset.mem_Icc.mp le).2
      exact (blocked S.val S.property md).not_ge (by rwa [Nat.mul_comm])
  have hinj : Function.Injective f := by
    intro S T he
    have hd : Step S.val = Step T.val := congrArg Sigma.fst he
    have hk' : S.val.card - 1 = T.val.card - 1 := congrArg Sigma.snd he
    have hk : S.val.card = T.val.card := by
      have hS := hsize S.val S.property
      have hT := hsize T.val T.property
      omega
    obtain ⟨_, p, hp⟩ := actual_step (hAP S.val S.property)
    obtain ⟨_, r, hr⟩ := actual_step (hAP T.val T.property)
    have hs : High S.val - Low S.val = (Step S.val : ℤ) * ((S.val.card : ℤ) - 1) := by
      simpa only [High, Low, dite_eq_left (hne S.val S.property)] using
        apAt_span_eq hp (hne S.val S.property)
    have ht : High T.val - Low T.val = (Step T.val : ℤ) * ((T.val.card : ℤ) - 1) := by
      simpa only [High, Low, dite_eq_left (hne T.val T.property)] using
        apAt_span_eq hr (hne T.val T.property)
    have hS := hend S.val S.property
    have hT := hend T.val T.property
    rw [hd, hk] at hs
    have heq : Low S.val = Low T.val ∧ High S.val = High T.val := by
      constructor <;> omega
    apply Subtype.ext
    exact same_step_equal_of_endpoints (hne S.val S.property) (hne T.val T.property)
      hp (by simpa only [hd] using hr) heq.1 heq.2
  have hh := Finset.card_le_card_of_injOn f hmaps hinj.injOn
  have incl : A⊆EndpointParameters t := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by change 1≤t; omega⟩,
      Finset.mem_Icc.mpr ⟨l,by simpa [one] using u⟩⟩
  have inc : B⊆EndpointParameters t := by
    intro x hx
    obtain ⟨d,mem⟩ := Finset.mem_sigma.mp hx
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp (rangeD d)
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp mem
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,u⟩,
      Finset.mem_Icc.mpr ⟨a,b.trans (Nat.div_le_div_right ht)⟩⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact (by decide : ¬2≤(1:ℕ)) (Finset.mem_Icc.mp (rangeD (Finset.mem_sigma.mp hx').1)).1
  have card := Finset.card_sdiff_add_card_eq_card (Finset.union_subset incl inc)
  have count : B.card=∑ d∈D,(h/d-2) := by
    unfold B
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun d _ => by rw [Nat.card_Icc]; omega
  rw [Finset.card_union_of_disjoint dis,count] at card
  have inj : Function.Injective one := fun _ _ e => congrArg Sigma.snd e
  dsimp only [A] at card hh
  rw [endpoint_parameters_card,Finset.card_image_of_injective _ inj,Nat.card_Icc] at card
  rw [Finset.card_univ,Fintype.card_coe] at hh
  omega

def eraseCost (p i n l c : ℝ) :=
  if p=0 then (if i=0 then (5/2)*(l-c)-60 else (106/100)*(n-c))
  else (if i=0 then (180/100)*(n-c) else (245/100)*(n-c))

def missing (code : ℕ) :=
  (Finset.Icc 2 116).filter fun d : ℕ => (code≠3 ∧ 2∣d) ∨ (code≠2 ∧ 3∣d)

private theorem amount {D : Finset ℕ} {v : ℕ} (lo : ∀ d∈D,0<d) (h : ℕ)
    (price : 100*v≤∑ d∈D,10000/d) :
    v*h ≤ 100*(∑ d∈D,(h/d-2))+300*D.card := by
  have one (d : ℕ) (hd : d∈D) : 10000/d*h ≤ 10000*(h/d-2)+30000 := by
    have bound := Nat.mul_le_mul_right h (Nat.div_mul_le_self 10000 d)
    have slack : h≤(h/d+1)*d := by
      have := Nat.mod_lt h (lo d hd)
      have eq := Nat.div_add_mod h d
      rw [Nat.succ_mul,Nat.mul_comm (h/d)]
      omega
    have cap := Nat.mul_le_mul_left 10000 slack
    have q : 10000/d*h≤10000*(h/d+1) := by
      apply Nat.le_of_mul_le_mul_right _ (lo d hd)
      rw [Nat.mul_right_comm,Nat.mul_assoc 10000]
      exact bound.trans cap
    omega
  have total := Finset.sum_le_sum one
  rw [←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at total
  have pay := (Nat.mul_le_mul_right h price).trans total
  rw [Nat.mul_assoc] at pay
  omega

theorem low {N c L : ℕ} {F : Finset (Finset ℤ)} {P : Finset ℤ} {p i : ℝ}
    (law : Legal (Ground N) F) (lt : c<L) (le : L≤N) (room : 350≤N-c)
    (mem : P∈F) (lower : ∀ x∈P,(L:ℤ)≤x)
    (even : p=0 ∨ ¬ExclusiveExterior.EvenRoot F c)
    (third : i=0 ∨ ¬ReachHead.TripleRoot F c) :
    (((LowCut F (c:ℤ)).filter fun S => ¬Step S=1).card:ℝ)+(N-c:ℕ)+eraseCost p i N L c ≤
      EndpointCount (N-c)+2 := by
  let A := (LowCut F (c:ℤ)).filter fun S => ¬Step S=1
  have data (S) (hs : S∈A) :=
    actual_large_AP_member (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have first (S) (hs : S∈A) : Low S=(c:ℤ) := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
  have root (S) (hs : S∈A) : (c:ℤ)∈S := first S hs ▸ (low_spec (isAP_nonempty (data S hs).2.1)).1
  have span (S) (hs : S∈A) : High S-Low S≤((N-c:ℕ):ℤ) := by
    have top := (mem_ground N _).mp (law.1 S (data S hs).1 (high_spec (isAP_nonempty (data S hs).2.1)).1)
    have := first S hs
    omega
  have bound {h} (ch : h≤N-c) {D : Finset ℕ} (inc : D⊆Finset.Icc 2 (N-c)) :=
    nonunit (F:=A) ch inc (q:=(c:ℤ)) (fun _ hs => (Finset.mem_filter.mp hs).2)
      (fun S hs => (data S hs).2.1) (fun S hs => (data S hs).2.2) first span
  have use (k v : ℕ) (u : k≠3 → p≠0) (w : k≠2 → i≠0)
      (check : 100*(v+1)≤∑ d∈missing k,10000/d ∧
        300*(missing k).card+350*v≤350*((∑ d∈missing k,10000/d)/100)) :
      (A.card:ℝ)+(N-c:ℕ)+(v:ℝ)/100*((N:ℝ)-c)≤EndpointCount (N-c)+2 := by
    have rangeD (d) (hd : d∈missing k) := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have pay := bound (h:=N-c) le_rfl (D:=missing k)
      (fun d hd => Finset.mem_Icc.mpr (by have := rangeD d hd;omega)) (by
        intro S hs kd
        exfalso
        obtain ⟨m,a,_⟩ := data S hs
        rcases (Finset.mem_filter.mp kd).2 with ⟨h,z⟩|⟨h,z⟩
        · exact (even.resolve_left (u h)) ⟨S,m,a,z,root S hs⟩
        exact (third.resolve_left (w h)) ⟨S,m,a,z,root S hs⟩)
    let x := (∑ d∈missing k,10000/d)/100
    have cash := amount (v:=x) (D:=missing k) (fun d hd => by have := rangeD d hd; omega)
      (N-c) (Nat.mul_div_le _ _)
    have vx : v≤x := by unfold x;omega
    have diff := Nat.mul_le_mul_left (N-c-350) vx
    rw [Nat.sub_mul (N-c) 350 v,Nat.sub_mul (N-c) 350 x] at diff
    have eq1 := Nat.mul_le_mul_right x room
    have eq2 := Nat.mul_le_mul_right v room
    have const : 300*(missing k).card+350*v≤350*x := check.2
    rw [Nat.mul_comm x] at cash
    have exactNat : 100*A.card+100*(N-c)+(N-c)*v≤100*EndpointCount (N-c)+200 := by omega
    have exactReal : 100*(A.card:ℝ)+100*((N-c:ℕ):ℝ)+((N-c:ℕ):ℝ)*v≤100*(EndpointCount (N-c):ℝ)+200 := by
      exact_mod_cast exactNat
    rw [Nat.cast_sub (by omega : c≤N)] at exactReal ⊢
    linarith only [exactReal]
  change (A.card:ℝ)+_+_≤_
  unfold eraseCost
  split_ifs with h g k
  · have pay := bound (h:=L-c-1) (by omega) (D:=Finset.Icc 2 20)
      (Finset.Icc_subset_Icc le_rfl (by omega)) (by
        intro S hs _
        have ne := isAP_nonempty (data S hs).2.1
        have neq : S≠P := by rintro rfl; have := lower _ (root S hs); omega
        obtain ⟨z,hz⟩ := isAP_nonempty (law.2 S (data S hs).1 P mem neq)
        have big := lower z (Finset.mem_inter.mp hz).2
        have top := (high_spec ne).2 z (Finset.mem_inter.mp hz).1
        obtain ⟨_,p0,ap⟩ := actual_step (data S hs).2.1
        have eq : High S-Low S=(Step S:ℤ)*((S.card:ℤ)-1) := by
          simpa only [High,Low,dite_eq_left ne] using apAt_span_eq ap ne
        have e : ((Step S*(S.card-1):ℕ):ℤ)=High S-Low S := by
          rw [eq,Nat.cast_mul,Nat.cast_sub (Finset.card_pos.mpr ne),Nat.cast_one]
        have := first S hs
        omega)
    have cash := amount (D:=Finset.Icc 2 20) (v:=250)
      (fun d hd => by have := Finset.mem_Icc.mp hd;omega) (L-c-1) (by decide +kernel)
    rw [Nat.card_Icc] at cash
    have v : 100*A.card+100*(N-c)+250*(L-c)≤100*EndpointCount (N-c)+6200 := by omega
    have realV : 100*(A.card:ℝ)+100*((N-c:ℕ):ℝ)+250*((L-c:ℕ):ℝ)≤100*(EndpointCount (N-c):ℝ)+6200 := by
      exact_mod_cast v
    rw [Nat.cast_sub lt.le] at realV
    linarith only [realV]
  · simpa using use 3 106 (by simp) (fun _ => g) (by decide +kernel)
  · simpa using use 2 180 (fun _ => h) (by simp) (by decide +kernel)
  · simpa using use 6 245 (fun _ => h) (fun _ => k) (by decide +kernel)

#print axioms low
end
end JSP233.ChainEnd
