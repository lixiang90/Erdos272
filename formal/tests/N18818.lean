module

public import PublicResults

namespace JSP233.N18818Tests
open StarCompletion ShortLayer
set_option format.width 160

example {N : ℕ} {F : Finset (Finset ℤ)} (lo : 18818 ≤ N)
    (legal : PublicResults.Legal (PublicResults.Ground N) F) : F.card ≤ PublicResults.B N :=
  PublicResults.upper_bound (by omega) legal

example (N : ℕ) (lo : 18818 ≤ N) : PublicResults.Value N = PublicResults.B N := PublicResults.exact_value N (by omega)

example (N : ℕ) (lo : 18818 ≤ N) : ∃ F : Finset (Finset ℤ),
    PublicResults.Legal (PublicResults.Ground N) F ∧ F.card=PublicResults.B N ∧
    ∀ G, PublicResults.Legal (PublicResults.Ground N) G → G.card≤F.card := PublicResults.optimal_family N (by omega)

example {F : Finset (Finset ℤ)} {P T : Finset ℤ} {c : ℤ}
    (legal : PublicResults.Legal (PublicResults.Ground 18862) F)
    (cut : FirstSparseCut20258.Cut 18862 F 42 c T)
    (least : ∀ S ∈ F, 41 ≤ S.card) (mem : P ∈ F) (size : P.card=41) : F.card ≤ PublicResults.B 18862 :=
  minimum41 (by decide) legal cut.crooked least mem size

example : (71/800 : ℚ)*18861^2+(8-1682)*18861+1682-820 = -611809/800 := by norm_num
example : (1+(18861/4 : ℕ) : ℚ) - 611809/800 = 3160991/800 := by norm_num
example : (88749/1000000 : ℚ)*18861^2+(13/2-41/40)*18861-
    (1-488/16000)*1682*18860-7000 = 912612336429/1000000 := by norm_num

/-- At the original boundary even the old length-tail bound suffices if
the full target is retained. This argument is independent of the new joint estimate. -/
public theorem endpoint_by_old_tail {F : Finset (Finset ℤ)} {P : Finset ℤ}
    (legal : PublicResults.Legal (PublicResults.Ground 18862) F) (omits : Omitters 18862 F)
    (least : ∀ S ∈ F, 41 ≤ S.card) (mem : P ∈ F) (size : P.card=41) :
    F.card + 3952 ≤ PublicResults.B 18862 := by
  classical
  have cap := TwoTransversals20258.actual_member (by decide : 2 ≤ 18862) (by decide) legal mem
    (Finset.card_pos.mp (by omega)) omits
  rw [size] at cap
  change (PrivatePairExistence.CrookedMembers F).card ≤ 31722520 at cap
  have ap := ProgressionPartition20258.actual_AP_partition (N:=18862) (k:=40) (by decide) legal ∅
    (by simp) (fun d _ S hs => least S (APClasses88404.subset F d hs))
  simp only [show (18862 : ℕ)-1=18861 by decide,Finset.sum_empty,Nat.add_zero] at ap
  have tail := LengthTailBound20258.forty (n:=18861) (by decide)
  have strict : ((ProgressionPartition20258.offTail 18861 40 ∅ : ℕ) : ℝ) < 146156335 :=
    tail.trans_lt (by norm_num)
  have bound : ProgressionPartition20258.offTail 18861 40 ∅ < 146156335 := by exact_mod_cast strict
  have apBudget : (F.filter IsAP).card ≤ 146156335 :=
    ap.trans (Nat.add_le_add_left (Nat.le_of_lt_succ bound) 1)
  have split : (F.filter IsAP).card+(PrivatePairExistence.CrookedMembers F).card=F.card :=
    Finset.card_filter_add_card_filter_not (s:=F) IsAP
  rw [show PublicResults.B 18862=177882807 by norm_num [PublicResults.B,Nat.choose_two_right]]
  clear ap bound strict tail
  omega

example : PublicResults.Value 18818 = 177053858 := by
  calc
    _ = PublicResults.B 18818 := PublicResults.paper_exact_value 18818 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

example : PublicResults.Value 18862 = 177882807 := by
  calc
    _ = PublicResults.B 18862 := PublicResults.exact_value 18862 (by decide)
    _ = _ := by norm_num [PublicResults.B,Nat.choose_two_right]

#print axioms minimum41
#print axioms PublicResults.exact_value
#print axioms endpoint_by_old_tail
end JSP233.N18818Tests
