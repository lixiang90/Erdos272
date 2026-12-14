module

public import Erdos272.Core.N200000.ActualCorePairs200000

@[expose] public section
namespace JSP233.GapCore
open StarCompletion APGeometry SourceBridge208 NearAP36 IntrinsicTriples208
open ActualRun200000 CoreNormal200000 CorePairHull200000 PairPool200000 RunTrace200000
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

variable {S P : Finset ℤ} {d p x : ℤ}

/-- Write the core step as h times the common scale g.
For each possible primitive step qg there is only one run through x. -/
def line (S P : Finset ℤ) (x g : ℤ) (q : ℕ) := P ∩ Run S (g*q) x

private theorem common_step {q : ℕ} (n : Normalization d (x-p))
    (cp : IsCoprime (q:ℤ) (n.h:ℤ)) (z : ℤ) (a : d∣z) (b : n.g*q∣z) : (q:ℤ)*d∣z := by
  obtain ⟨k,hk⟩ := a
  rw [hk] at b
  conv_rhs at b => lhs; rw [n.step_eq,mul_comm]
  rw [mul_assoc] at b
  have qr : (q:ℤ) ∣ (n.h:ℤ)*k := (mul_dvd_mul_iff_left (ne_of_gt n.g_pos)).mp b
  obtain ⟨v,hv⟩ := cp.dvd_of_dvd_mul_left qr
  exact ⟨v,by rw [hk,hv]; ring⟩

private theorem line_at (n : Normalization d (x-p)) (hx : x∈S) (hp : APAt d p P)
    {q : ℕ} (pos : 0<q) (cp : IsCoprime (q:ℤ) (n.h:ℤ))
    {a : ℤ} (ha : a∈line S P x n.g q) :
    APAt ((q:ℤ)*d) a (line S P x n.g q) := by
  obtain ⟨u,v⟩ := Finset.mem_inter.mp ha
  have r := run_at (mul_pos n.g_pos (show (0:ℤ)<q by exact_mod_cast pos)) hx
  obtain ⟨hd,l,h,f⟩ := apAt_rebase hp u
  obtain ⟨_,i,j,w⟩ := apAt_rebase r v
  refine ⟨mul_pos (by exact_mod_cast pos) hd,max l i,min h j,?_⟩
  intro z
  change z ∈ P ∩ Run S (n.g*q) x ↔ _
  rw [Finset.mem_inter]
  refine (and_congr (f z) (w z)).trans ?_
  constructor
  · rintro ⟨⟨s,t,b⟩,y,e,c⟩
    exact ⟨max_le s y,le_min t e,common_step n cp _ b c⟩
  · rintro ⟨s,t,b⟩
    have dv : n.g*q∣(q:ℤ)*d := ⟨(n.h:ℤ),by linear_combination (q:ℤ)*n.step_eq⟩
    exact ⟨⟨(le_max_left ..).trans s,t.trans (min_le_left ..),dvd_trans (dvd_mul_left ..) b⟩,
      (le_max_right ..).trans s,t.trans (min_le_right ..),dvd_trans dv b⟩

theorem line_size (n : Normalization d (x-p)) (hx : x∈S) (hp : APAt d p P)
    {q : ℕ} (pos : 0<q) (cp : IsCoprime (q:ℤ) (n.h:ℤ)) :
    (line S P x n.g q).card ≤ (P.card+q-1)/q ∧
    ((line S P x n.g q).card-1)*(n.h-1) ≤ (S \ P).card := by
  let I := line S P x n.g q
  let R := Run S (n.g*q) x
  rcases I.eq_empty_or_nonempty with hz|⟨z,hz⟩
  · change I.card ≤ _ ∧ (I.card-1)*_≤_
    simp [hz]
  have f := line_at n hx hp pos cp hz
  refine ⟨coarse_subAP_card f hp Finset.inter_subset_left le_rfl pos rfl,?_⟩
  have r : APAt (n.g*q) x R :=
    run_at (mul_pos n.g_pos (show (0:ℤ)<q by exact_mod_cast pos)) hx
  have bound := coarse_subAP_card f r Finset.inter_subset_right le_rfl n.h_pos
    (by linear_combination (q:ℤ)*n.step_eq)
  have left := (Nat.le_div_iff_mul_le n.h_pos).mp bound
  have rest : R \ P ⊆ S \ P := Finset.sdiff_subset_sdiff (run_subset ..) (Finset.Subset.refl _)
  have sum := Finset.card_sdiff_add_card_inter R P
  rw [Finset.inter_comm] at sum
  change (R \ P).card+I.card=R.card at sum
  change I.card*n.h≤R.card+n.h-1 at left
  change (I.card-1)*(n.h-1)≤_
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,one_mul]
  have := Finset.card_le_card rest
  have := Finset.card_pos.mpr (show I.Nonempty from ⟨z,hz⟩)
  omega

theorem class_of (n : Normalization d (x-p)) (hp : APAt d p P)
    {a b : ℤ} (ha : a∈P) (hb : b∈P) (lt : a<b) :
    ∃ q : ℕ, 0<q ∧ IsCoprime (q:ℤ) (n.h:ℤ) ∧
      (Int.gcd (b-a) (x-a):ℤ) = n.g*q := by
  have dv : d∣a-p := by obtain ⟨_,_,_,f⟩ := hp;exact ((f a).mp ha).2.2
  obtain ⟨i,hi⟩ := dv
  obtain ⟨j,hj⟩ := apAt_dvd_sub hp ha hb
  have eq : b-a=n.g*((n.h:ℤ)*j) := by linear_combination hj + j*n.step_eq
  have pt : x-a=n.g*(n.ell-(n.h:ℤ)*i) := by
    linear_combination n.point_eq - hi - i*n.step_eq
  have cp : IsCoprime (n.h:ℤ) (n.ell-(n.h:ℤ)*i) :=
    IsCoprime.sub_mul_left_right_iff.mpr (coprime_of_gcd_one n.coprime)
  have ne : (n.h:ℤ)*j≠0 := by intro h;rw [h,mul_zero] at eq;omega
  refine ⟨Int.gcd ((n.h:ℤ)*j) (n.ell-(n.h:ℤ)*i),Int.gcd_pos_of_ne_zero_left _ ne,
    (cp.of_isCoprime_of_dvd_right (Int.gcd_dvd_right _ _)).symm,?_⟩
  rw [eq,pt,Int.gcd_mul_left,Nat.cast_mul,Int.natCast_natAbs,abs_of_pos n.g_pos]

#print axioms line_size
end
end JSP233.GapCore
