module

public import Erdos272.Counting.N10000.SpacingBudget

@[expose] public section
namespace JSP233.SpacingWindow
open StarCompletion
open DivisorWindow (region)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

/-- The five prices correspond to the consecutive gap ranges ending at
511, 1023, 2047, 4095 and 10999. -/
abbrev Line := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def caps : List Line :=
  [(30,468,9,9,6,5,4),(35,569,11,10,8,8,5),
   (40,727,15,14,10,9,6),(45,875,17,16,12,10,7),
   (50,1042,19,18,15,13,8),(55,1148,20,19,17,14,11),
   (60,1330,23,23,22,19,13),(65,1521,26,25,25,20,14),
   (70,1698,31,31,27,22,19),(75,1906,34,34,29,23,20),
   (80,2143,43,43,33,28,25),(85,2317,46,46,44,30,27),
   (90,2539,54,54,50,32,29),(95,2720,58,57,53,41,31)]

def check : Line → Bool
  | (a,u,p,q,r,s,t) => decide (a≤100 ∧ budget a 1 35 p≤u ∧ budget a 512 39 q≤u ∧
      budget a 1024 43 r≤u ∧ budget a 2048 47 s≤u ∧ budget a 4096 53 t≤u)

def look (a : ℕ) : List Line → ℕ
  | [] => 11000
  | r::rs => if a=r.1 then r.2.1 else look a rs

def width (a : ℕ) := look a caps

theorem region_cost {x y : ℤ} {N : ℕ} (xy : x<y)
    (gap : (y-x).toNat<N) (cap : N≤11000) (a : ℕ) :
    (Ground N ∩ region x y a).card ≤ width a := by
  have ok : caps.all check=true := by decide +kernel
  unfold width
  generalize caps = cs at *
  induction cs with
  | nil =>
    simpa only [look,ground_card] using (Finset.card_le_card
      (Finset.inter_subset_left : Ground N ∩ region x y a ⊆ Ground N)).trans
        ((ground_card N).le.trans cap)
  | cons z zs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    rw [look]
    split
    · next ha =>
      subst a
      obtain ⟨a,u,p,q,r,s,t⟩ := z
      simp only [check,decide_eq_true_eq] at ok
      obtain ⟨⟨top,hp,hq,hr,hs,ht⟩,_⟩ := ok
      let d := (y-x).toNat
      have pos : 0<d := by dsimp [d]; omega
      have pay {l m v i : ℕ} (hl : 0<l) (ld : l≤d) (dm : d≤m)
          (bound : m^4<2^(v+1)) (cost : budget a l v i≤u) :
          (Ground N ∩ region x y a).card ≤ u :=
        (bounded_region xy hl ld cap).trans
          ((charged pos ((Nat.pow_le_pow_left dm 4).trans_lt bound) top i).trans cost)
      by_cases h : d≤511
      · exact pay (by decide) pos h (by decide) hp
      by_cases h' : d≤1023
      · exact pay (by decide) (by omega) h' (by decide) hq
      by_cases h'' : d≤2047
      · exact pay (by decide) (by omega) h'' (by decide) hr
      by_cases h3 : d≤4095
      · exact pay (by decide) (by omega) h3 (by decide) hs
      exact pay (by decide) (by omega) (by dsimp only [d]; omega : d≤10999) (by decide) ht
    · exact ih ok.2

#print axioms region_cost
end JSP233.SpacingWindow
