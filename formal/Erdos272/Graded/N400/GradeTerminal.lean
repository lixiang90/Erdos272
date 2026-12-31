module

public import Erdos272.Graded.N400.GradeReserve
public import Erdos272.Graded.N400.GradeInterior

@[expose] public section
namespace JSP233.GradeTerminal
open StarCompletion PrivatePairExistence StarResources30 CrossLine30 LongTerminal35 GradeGap
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The part of the short-core cost not absorbed by the interior. -/
def extra (N c : ℕ) := (122*N/1000+1-c)/2

/-- The shorter ground has room for fewer exceptions. Raise the
interval length threshold by two percentage points below 400. -/
def rate (N : ℕ) := if 400≤N then 112 else 116

private def bill (N c : ℕ) :=
  ((N-c)/4-rate N*N/600)+(((N-c)/6-rate N*N/1000)+(((N-c)/8-rate N*N/1000)+
    (((N-c)/10-rate N*N/1400)+(((N-c)/12-rate N*N/1400)+(((N-c)/14-rate N*N/1800)+
    (((N-c)/16-rate N*N/1800)+(((N-c)/18-rate N*N/2200)+(((N-c)/22-rate N*N/2600)+
    (((N-c)/26-rate N*N/3000)+(((N-c)/30-rate N*N/3400)))))))))))

/-- The strips decrease with c. In the first strip the two half-length
costs add up to a constant. Two more endpoint bounds cover the rest. -/
private theorem cost {N c : ℕ} (lo : 270≤N) (hi : N≤698) (pos : 1≤c) (right : 200*c≤88*N) :
    (c-1)/2 + (holes N c (rate N*N/200)).card + extra N c + 3 ≤ (N-1)/4 := by
  have pay (x : ℕ) (le : x≤c) : (holes N c (rate N*N/200)).card ≤ bill N x := by
    rw [show bill N x=∑ p∈exceptions, ((N-x)/p.1 - rate N*N/(200*(p.1-p.2))) by
      simp [bill,exceptions]]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro p hp
    have base : (run N c (rate N*N/200) p.1 p.2).card≤(N-c)/p.1-rate N*N/(200*(p.1-p.2)) :=
      Finset.card_image_le.trans_eq (by rw [Nat.card_Ioc,Nat.div_div_eq_div_mul])
    apply base.trans
    exact Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) _
  have ok : (List.range' 270 429).all (fun n =>
      decide (122*n/1000/2 + bill n 1 + 3 ≤ (n-1)/4 ∧
        n/7 + bill n (122*n/1000) + 3 ≤ (n-1)/4 ∧
        22*n/100 + bill n (2*n/7) + 3 ≤ (n-1)/4))=true := by decide +kernel
  obtain ⟨a,b,d⟩ := of_decide_eq_true (List.all_eq_true.mp ok N
    (List.mem_range'_1.mpr ⟨lo,by omega⟩))
  unfold extra
  by_cases left : c≤122*N/1000+1
  · have := pay _ pos
    omega
  by_cases mid : 7*c≤2*N
  · have := pay (122*N/1000) (by omega)
    omega
  have := pay (2*N/7) (by omega)
  omega

/-- Remove the reserved pairs from each of the two resource pools.
The eleven exceptional progressions are charged once globally. -/
private theorem resources {N c L R k : ℕ} {H : Finset (Finset ℤ)} {I : Finset (ℕ×ℕ)}
    (lo : 16≤N) (hi : N≤698) (hc : 1≤c) (hcN : c≤N) (hLR : L≤R)
    (hv : ValidIntervals N c L R I) (hlegal : Legal (Ground N) (H∪Intervals I))
    (hroot : Rooted H (c:ℤ))
    (hk : 112*N<200*(k+1)) (long : ∀ p∈I, k≤(Interval p).card) :
    H.card+(Reserved c N I).card≤(APSmall H).card+(c-1)/2+
      (PairUniverse (c:ℤ) (Ground N)).card+(holes N c k).card := by
  have wide (Q) (hQ : Q∈Reserved c N I) :
      ∃ u v : ℤ, Q={u,v} ∧ (c:ℤ)<u ∧ v≤N ∧ (k:ℤ)<v-u := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨mem,inner⟩ := Finset.mem_filter.mp hp
    obtain ⟨a,b,d,e⟩ := hv p mem
    have len := long p mem
    unfold Interval at len
    rw [Int.card_Icc] at len
    exact ⟨(p.1:ℤ)-1,(p.2:ℤ)+1,rfl,by omega,by omega,by omega⟩
  have far : Far N c (Reserved c N I) := by
    intro Q hQ
    obtain ⟨u,v,eq,cu,vN,len⟩ := wide Q hQ
    exact ⟨u,v,eq,cu,vN,by omega⟩
  let W := Reserved c N I \ holes N c k
  have keep : W⊆Reserved c N I := Finset.sdiff_subset
  have cropped : Far N c W := fun Q hQ => far Q (keep hQ)
  have hH : Legal (Ground N) H := ⟨fun S hS => hlegal.1 S (Finset.mem_union_left _ hS),
    fun S hS T hT he => hlegal.2 S (Finset.mem_union_left _ hS) T (Finset.mem_union_left _ hT) he⟩
  let T := TriplePairs (c:ℤ) H
  let P := APResourcePool c (APLarge H) \ W
  let A := OutsideAvailable (c:ℤ) (Ground N) H W
  let U := PairUniverse (c:ℤ) (Ground N)
  have hPC : P⊆CoveredAPBadPairs (c:ℤ) (Ground N) H :=
    Finset.sdiff_subset.trans (actual_AP_pool_subset_covered _ _ _ hH.1)
  have hAA : A⊆AvailableBadPairsAt (c:ℤ) (Ground N) H := Finset.sdiff_subset
  have hdTP : Disjoint T P := (triples_disjoint_covered (c:ℤ) (Ground N) H hH hroot).mono_right hPC
  have hdTA : Disjoint T A := (triples_disjoint_available (c:ℤ) (Ground N) H hH hroot).mono_right hAA
  have hdPA : Disjoint P A := (covered_disjoint_available (c:ℤ) (Ground N) H).mono hPC hAA
  have hdTW : Disjoint T W := by
    apply Finset.disjoint_left.mpr
    intro Q hT hW
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    exact root_triple_erase_not_reserved N c L R H I hc hLR hv hlegal hroot
      (Finset.mem_filter.mp hS).1 (keep hW)
  have hdPW : Disjoint P W := Finset.sdiff_disjoint
  have hdAW : Disjoint A W := Finset.sdiff_disjoint
  have hd1 : Disjoint (T∪P) A := Finset.disjoint_union_left.mpr ⟨hdTA,hdPA⟩
  have hd2 : Disjoint (T∪P∪A) W := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hdTW,hdPW⟩,hdAW⟩
  have hsub : T∪P∪A∪W⊆U := by
    apply Finset.union_subset
    · apply Finset.union_subset
      · exact Finset.union_subset (fun Q hQ => (triplePair_properties (c:ℤ) (Ground N) H hH hroot hQ).1)
          (hPC.trans (covered_subset_pairUniverse (c:ℤ) (Ground N) H))
      · exact hAA.trans (available_subset_pairUniverse (c:ℤ) (Ground N) H)
    · exact fun Q hQ => (reserved_geometry N c L R I hc hLR hv (keep hQ)).1
  have hc0 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hdTP] at hc0
  rw [show T.card=(APTriples H).card from triplePairs_card (c:ℤ) H hroot] at hc0
  have ap := GradeReserve.pool (F:=APLarge H) hi ((mem_ground _ _).mpr ⟨by omega,by omega⟩)
    (fun S hS => hH.1 S (Finset.mem_filter.mp hS).1)
    (fun S hS => (Finset.mem_filter.mp hS).2.1)
    (fun S hS => hroot S (Finset.mem_filter.mp hS).1)
    (fun S hS => (Finset.mem_filter.mp hS).2.2) cropped
  have crooked := crooked_outside_available_card (W:=W) hH hroot
    (fun S hS bad => witness lo (hroot S hS) bad far (by
      intro u v lt h
      obtain ⟨x,y,eq,_,_,len⟩ := wide _ h
      have := ordered_pair_injective lt (by omega : x<y) eq
      omega)
      (fun _ _ => legal_root_interval_between N c L R H I hLR hv hlegal hroot hS))
  unfold P A U at hc0
  have total := family_partition H
  have pay : (Reserved c N I).card ≤ W.card + (holes N c k).card := by
    have a := Finset.card_sdiff_add_card_inter (Reserved c N I) (holes N c k)
    have b : ((Reserved c N I) ∩ holes N c k).card≤(holes N c k).card :=
      Finset.card_le_card Finset.inter_subset_right
    unfold W; omega
  omega

/-- Only the minimum length of the intervals enters the cost of the
exceptional pairs. The boundary can pay any part of this cost. -/
theorem finish {N c L R k : ℕ} {H : Finset (Finset ℤ)} {I : Finset (ℕ×ℕ)}
    (lo : 16≤N) (hi : N≤698) (hc : 1≤c) (hcN : c≤N) (hLR : L≤R)
    (hv : ValidIntervals N c L R I) (hlegal : Legal (Ground N) (H∪Intervals I))
    (hroot : Rooted H (c:ℤ)) (hk : 112*N<200*(k+1)) (long : ∀ p∈I, k≤(Interval p).card)
    (e : ℕ) (small : (APSmall H).card+(Boundary c N I).card+e+(c-1)/2+
      (holes N c k).card ≤ N+(N-1)/4) :
    (H∪Intervals I).card+e≤B N := by
  have hr := resources lo hi hc hcN hLR hv hlegal hroot hk long
  have hp := reserved_card_partition N c L R I hLR hv
  have hd : Disjoint H (Intervals I) := by
    apply Finset.disjoint_left.mpr
    intro S hS hI
    obtain ⟨p,hpI,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨hcp,_,_,_⟩ := hv p hpI
    have hh := hroot (Interval p) hS
    simp only [Interval,Finset.mem_Icc] at hh
    omega
  have hf : (H∪Intervals I).card=H.card+I.card := by
    rw [Finset.card_union_of_disjoint hd,intervals_card N c L R I hLR hv]
  have hU : (PairUniverse (c:ℤ) (Ground N)).card=(N-1).choose 2 := by
    unfold PairUniverse
    rw [Finset.card_powersetCard,Finset.card_erase_of_mem ((mem_ground _ _).mpr ⟨by omega,by omega⟩),ground_card]
  have hchoose : N.choose 2=(N-1)+(N-1).choose 2 := by
    calc
      N.choose 2=((N-1)+1).choose (1+1) := by congr 1; omega
      _=(N-1).choose 1+(N-1).choose 2 := Nat.choose_succ_succ _ _
      _=(N-1)+(N-1).choose 2 := by simp
  rw [hU] at hr
  unfold B
  rw [hf,hchoose]
  omega

theorem bound {N c L R : ℕ} {H : Finset (Finset ℤ)} {I : Finset (ℕ×ℕ)}
    (lo : 270≤N) (hi : N≤698) (hc : 1≤c) (right : 200*c≤88*N) (hLR : L≤R)
    (hv : ValidIntervals N c L R I) (hlegal : Legal (Ground N) (H∪Intervals I))
    (hroot : Rooted H (c:ℤ)) (long : ∀ p∈I, rate N*N≤200*(Interval p).card)
    (e : ℕ) (small : (APSmall H).card+(Boundary c N I).card+e≤N+3+extra N c) :
    (H∪Intervals I).card+e≤B N := by
  have base : 112*N≤rate N*N := by unfold rate; split <;> omega
  refine finish (k:=rate N*N/200) (by omega) hi hc (by omega) hLR hv hlegal hroot (by omega)
    (fun p hp => by have := long p hp; omega) e ?_
  have := cost lo hi hc right
  omega

end JSP233.GradeTerminal
