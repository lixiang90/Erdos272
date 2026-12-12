module

public import Erdos272.Counting.N7500.WeightMass

@[expose] public section
namespace JSP233.TripleWindow
open StarCompletion
open WeightWindow (region bounded_region charged budget)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

/-- Each pair gives the top of a gap interval and the integer budget on
the logarithmic weights of the prime factors. -/
def gaps : List (ℕ × ℕ) :=
  [(255,31),(430,34),(511,35),(608,36),(724,37),(861,38),
   (1023,39),(1448,41),(2047,43),(4095,47),(7999,51)]

def verify (a u : ℕ) : ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | l, [], _ => decide (8000≤l)
  | l, (r,v)::gs, t::ts =>
    decide (r^4<2^(v+1) ∧ budget a l v t≤u) && verify a u (r+1) gs ts
  | _, _::_, [] => false

abbrev Line := ℕ × ℕ × List ℕ

def caps : List Line :=
  [(30,386,[9,8,8,8,8,8,7,6,5,5,3]),(35,464,[11,10,10,9,9,9,8,8,7,7,5]),
   (40,580,[13,13,13,12,11,10,9,9,9,8,6]),(45,708,[16,15,14,13,13,13,13,12,12,9,7]),
   (50,829,[20,16,15,15,15,15,15,15,13,11,8]),(55,913,[21,18,17,17,17,17,17,16,14,12,11]),
   (60,1061,[24,23,23,23,23,23,22,21,19,14,12]),(65,1200,[26,25,25,25,25,25,25,23,21,16,13]),
   (70,1326,[30,30,30,30,30,29,28,27,23,20,18]),(75,1505,[33,33,33,33,32,32,31,29,25,22,19])]

def check (r : Line) := decide (r.1≤100) && verify r.1 r.2.1 1 gaps r.2.2

def look (a : ℕ) : List Line → ℕ
  | [] => 8000
  | r::rs => if a=r.1 then r.2.1 else look a rs

def width (a : ℕ) := look a caps

private theorem paid {x y : ℤ} {N a l u : ℕ} {gs : List (ℕ × ℕ)} {ts : List ℕ}
    (xy : x<y) (gap : (y-x).toNat<N) (cap : N≤8000) (top : a≤100)
    (lo : 0<l) (lb : l≤(y-x).toNat) (checked : verify a u l gs ts=true) :
    (Ground N ∩ region x y a).card ≤ u := by
  induction gs generalizing l ts with
  | nil =>
    simp only [verify,decide_eq_true_eq] at checked
    omega
  | cons g gs ih =>
    obtain ⟨r,v⟩ := g
    cases ts with
    | nil => simp [verify] at checked
    | cons t ts =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
      by_cases h : (y-x).toNat≤r
      · exact (bounded_region xy lo lb cap).trans
          ((charged (by omega : 0<(y-x).toNat)
            ((Nat.pow_le_pow_left h 4).trans_lt checked.1.1) top t).trans checked.1.2)
      · exact ih (by omega : 0<r+1) (by omega) checked.2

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
    simp only [List.all_cons,check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [look]
    split
    · next he =>
      subst a
      exact paid xy gap cap ok.1.1 (by decide) (by omega) ok.1.2
    · exact ih ok.2

#print axioms region_cost
end JSP233.TripleWindow
