module

public import Erdos272.Retention.N2300.ClippedMatching
public import Erdos272.Counting.TerminalDeficit51

@[expose] public section

/-! Actual reserved-pair restoration under the joint terminal gates. -/
namespace JSP233.ClippedTerminal
open StarCompletion PrivatePairExistence StarResources30 StepHall33 LongTerminal35
open ExteriorWitness36 APGeometry KKRetention32 Restore33 DenseDeletion40 JointFringe44 ThinFringe33
open TerminalDeficit51
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actual_coprime_prefix_core_seven {N c L R d h m : ℕ}
    (_hN : N<10010) (hcL : c<L) (_hLR : L≤R) (hRN : R≤N)
    (hd : 0<d) (hdL : d≤L-c) (hthin : ClippedRatio.AtRoot N c L R)
    (hmR : R<c+m*d) (hmN : c+m*d≤N) (hhalf : R+c<2*(c+h*d)) :
    ∃ j,L≤c+j*d ∧ j≤h ∧ Nat.Coprime j m :=
  hthin.prefix hcL _hLR hRN d h m hd hdL hmR hmN hhalf

theorem exterior_intrinsic_contradiction {N c L R : ℕ} {S : Finset ℤ}
    (hN : N<10010) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hthin : ClippedRatio.AtRoot N c L R)
    (hsub : S⊆Ground N) (hc : (c:ℤ)∈S) (hbad : ¬IsAP S)
    (hcorner : ∀ Q, IntrinsicPair (c:ℤ) S Q → ExteriorPair (c:ℤ) (L:ℤ) (R:ℤ) Q)
    (hbetween : ∀ u v : ℤ, u<v → IntrinsicPair (c:ℤ) S {u,v} →
      ∃ x∈S, u<x ∧ x<v) : False := by
  have hLRZ : (L:ℤ)≤R := by exact_mod_cast hLR
  have hmin := all_intrinsic_exterior_minimum hc hbad hLRZ hcorner
  have hclosed := all_intrinsic_exterior_closed hc hcorner
  obtain ⟨d,z,hdL,hp,htail⟩ := exterior_actual_prefix hc hbad hLRZ hcorner
  have hwide : 2*(L:ℤ)≤(R:ℤ)+c := by
    have w := hthin.width
    have l := hthin.left
    exact_mod_cast (show 2*L≤R+c by omega)
  have hzL := actual_prefix_reaches_core hc hp htail hwide hbetween
  have hgrid : ∀ x∈S, (d:ℤ)∣x-c := by
    intro x hx
    by_cases hxR : x≤(R:ℤ)
    · exact hp.prefix_dvd x hx hxR
    · exact (actual_prefix_tail_grid hp hmin hzL hx (by omega) hclosed).1
  have hne : S.Nonempty := ⟨c,hc⟩
  let v := S.max' hne
  have hvS : v∈S := Finset.max'_mem S hne
  have hmax : ∀ x∈S, x≤v := fun x hx => Finset.le_max' S x hx
  have hRv : (R:ℤ)<v := by
    obtain ⟨w,hw,hRw⟩ := htail
    have hh := hmax w hw
    omega
  have hvN : v≤N := ((mem_ground N v).mp (hsub hvS)).2
  obtain ⟨h,hzeq⟩ := nat_grid_index hp.step_pos hp.top_gt.le (hp.prefix_dvd z hp.top_mem hp.top_le)
  obtain ⟨m,hveq⟩ := nat_grid_index hp.step_pos (hmin v hvS) (hgrid v hvS)
  have hdNatL : d≤L-c := by omega
  have hmR : R<c+m*d := by
    exact_mod_cast (show (R:ℤ)<(c:ℤ)+(m:ℤ)*d by omega)
  have hmN : c+m*d≤N := by
    exact_mod_cast (show (c:ℤ)+(m:ℤ)*d≤N by omega)
  have hhalf : R+c<2*(c+h*d) := by
    have hh := (actual_prefix_tail_grid hp hmin hzL hvS hRv hclosed).2
    exact_mod_cast (show (R:ℤ)+c<2*((c:ℤ)+(h:ℤ)*d) by omega)
  obtain ⟨j,hjL,hjh,hcop⟩ := ClippedTerminal.actual_coprime_prefix_core_seven
    hN hcL hLR hRN hp.step_pos hdNatL hthin hmR hmN hhalf
  let u : ℤ := c+(j:ℤ)*d
  have huL : (L:ℤ)≤u := by dsimp [u]; exact_mod_cast hjL
  have hcu : (c:ℤ)≤u := by dsimp [u]; exact le_add_of_nonneg_right (by positivity)
  have huz : u≤z := by
    have hm := Nat.mul_le_mul_right d hjh
    have hmZ : (j:ℤ)*d≤(h:ℤ)*d := by exact_mod_cast hm
    dsimp [u]
    omega
  have huS : u∈S := hp.fill u hcu huz ⟨(j:ℤ),by dsimp [u]; ring⟩
  have huv : u≤v := hmax u huS
  have hgcd : Int.gcd (u-c) (v-c)=d := by
    rw [hveq]
    exact coprime_grid_gcd (c:ℤ) d j m hcop
  have hcl : ∀ x, CompletionAt (c:ℤ) u v x → x∈S :=
    hclosed u huS v hvS (pair_not_exterior_lower huL (by omega))
  exact hbad (completed_maximum_grid_isAP hc hp.step_pos hcu huv hmin hmax hgrid hgcd hcl)

theorem exists_intrinsic_outside_exterior {N c L R : ℕ} {S : Finset ℤ}
    {W : Finset (Finset ℤ)} (hN : N<10010) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hthin : ClippedRatio.AtRoot N c L R)
    (hsub : S⊆Ground N) (hc : (c:ℤ)∈S) (hbad : ¬IsAP S)
    (hW : ∀ Q∈W, ExteriorPair (c:ℤ) (L:ℤ) (R:ℤ) Q)
    (hbetween : ∀ u v : ℤ, u<v → ({u,v}:Finset ℤ)∈W → ∃ x∈S, u<x ∧ x<v) :
    ∃ Q, IntrinsicPair (c:ℤ) S Q ∧ Q∉W := by
  by_contra hnone
  have hin : ∀ Q, IntrinsicPair (c:ℤ) S Q → Q∈W := by
    intro Q hQ
    by_contra hh
    exact hnone ⟨Q,hQ,hh⟩
  exact exterior_intrinsic_contradiction hN hcL hLR hRN hthin hsub hc hbad
    (fun Q hQ => hW Q (hin Q hQ))
    (fun u v huv hQ => hbetween u v huv (hin {u,v} hQ))

theorem actual_reserved_avoiding_intrinsic (N c L R : ℕ) (H : Finset (Finset ℤ))
    (I : Finset (ℕ×ℕ)) (hN : N<10010) (hc : 1≤c) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hthin : ClippedRatio.AtRoot N c L R)
    (hv : ValidIntervals N c L R I) (hlegal : Legal (Ground N) (H∪Intervals I))
    (hroot : Rooted H (c:ℤ)) {S : Finset ℤ} (hS : S∈H) (hbad : ¬IsAP S) :
    ∃ Q, IntrinsicPair (c:ℤ) S Q ∧ Q∉Reserved c N I := by
  exact exists_intrinsic_outside_exterior hN hcL hLR hRN hthin
    (hlegal.1 S (Finset.mem_union_left _ hS)) (hroot S hS) hbad
    (fun Q hQ => (reserved_geometry N c L R I hc hLR hv hQ).2)
    (fun u v huv hQ => legal_root_interval_between N c L R H I hLR hv hlegal hroot hS huv hQ)

theorem actual_crooked_reserved_avoiding_witnesses (N c L R : ℕ) (H : Finset (Finset ℤ))
    (I : Finset (ℕ×ℕ)) (hN : N<10010) (hc : 1≤c) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hthin : ClippedRatio.AtRoot N c L R)
    (hv : ValidIntervals N c L R I) (hlegal : Legal (Ground N) (H∪Intervals I))
    (hroot : Rooted H (c:ℤ)) : CrookedWitnesses (c:ℤ) H (Reserved c N I) := by
  intro S hS hbad
  exact actual_reserved_avoiding_intrinsic N c L R H I hN hc hcL hLR hRN hthin hv hlegal hroot hS hbad

theorem actual_root_large_with_reservation (N c L R : ℕ) (H : Finset (Finset ℤ))
    (I : Finset (ℕ×ℕ)) (hN : N<10010) (hc : 1≤c) (hcL : c<L) (hLR : L≤R) (hRN : R≤N)
    (hthin : ClippedRatio.AtRoot N c L R)
    (hv : ValidIntervals N c L R I) (hlegal : Legal (Ground N) (H∪Intervals I))
    (hroot : Rooted H (c:ℤ)) :
    H.card+(Reserved c N I).card≤(APSmall H).card+(c-1)/2+
      (PairUniverse (c:ℤ) (Ground N)).card := by
  have hH : Legal (Ground N) H :=
    ⟨fun S hS => hlegal.1 S (Finset.mem_union_left _ hS),
      fun S hS T hT he => hlegal.2 S (Finset.mem_union_left _ hS) T (Finset.mem_union_left _ hT) he⟩
  have hAP := ClippedMatching.actual_core_root_AP_card N c L R (APLarge H) hN hc hcL hLR hRN
    hthin
    (fun S hS => hH.1 S (Finset.mem_filter.mp hS).1)
    (fun S hS => (Finset.mem_filter.mp hS).2.1)
    (fun S hS => hroot S (Finset.mem_filter.mp hS).1)
    (fun S hS => (Finset.mem_filter.mp hS).2.2)
  have hC := crooked_outside_available_card hH hroot
    (actual_crooked_reserved_avoiding_witnesses N c L R H I hN hc hcL hLR hRN hthin hv hlegal hroot)
  have hp := actual_root_resources_with_reservation N c L R H I hc hLR hv hlegal hroot
  have hf := family_partition H
  change (APTriples H).card+(CoreAP36.CoreAPPairs N c L R (APLarge H)).card+
    (OutsideAvailable (c:ℤ) (Ground N) H (Reserved c N I)).card+(Reserved c N I).card≤
      (PairUniverse (c:ℤ) (Ground N)).card at hp
  omega

#print axioms actual_root_large_with_reservation
end
end JSP233.ClippedTerminal
