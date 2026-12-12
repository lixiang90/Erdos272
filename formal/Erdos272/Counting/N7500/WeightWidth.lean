module

public import Erdos272.Counting.N7500.WeightColumns

@[expose] public section
namespace JSP233.WeightWindow
open StarCompletion
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

/-- The five prices correspond to the consecutive gap ranges ending at
511, 1023, 2047, 4095 and 7999. -/
abbrev Line := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def caps : List Line :=
  [(30,408,8,8,5,5,3),(35,498,10,9,8,7,5),
   (40,623,13,11,9,8,6),(45,759,15,13,12,9,7),
   (50,894,16,15,15,11,8),(55,992,18,17,16,12,11),
   (60,1143,23,23,19,14,12),(65,1301,25,25,21,16,13),
   (70,1446,30,29,24,20,18),(75,1637,33,32,26,22,19)]

def check : Line → Bool
  | (a,u,p,q,r,s,t) => decide (a≤100 ∧ budget a 1 35 p≤u ∧ budget a 512 39 q≤u ∧
      budget a 1024 43 r≤u ∧ budget a 2048 47 s≤u ∧ budget a 4096 51 t≤u)

def look (a : ℕ) : List Line → ℕ
  | [] => 8000
  | r::rs => if a=r.1 then r.2.1 else look a rs

def width (a : ℕ) := look a caps

theorem region_cost {x y : ℤ} {N : ℕ} (xy : x<y)
    (gap : (y-x).toNat<N) (cap : N≤8000) (a : ℕ) :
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
      exact pay (by decide) (by omega) (by dsimp only [d]; omega : d≤7999) (by decide) ht
    · exact ih ok.2

#print axioms region_cost
end JSP233.WeightWindow
