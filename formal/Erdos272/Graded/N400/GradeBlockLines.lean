module

public import Erdos272.Graded.N400.GradeBlock

@[expose] public section
namespace JSP233.GradeBlock
open StarCompletion GradeWindow GradeMass GradePacking
open FirstSparseCut20258 PrivatePairExistence SourceBridge208 Density41 SparseSmall39
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {N m s d : ℕ} {F A : Finset (Finset ℤ)} {c x y : ℤ} {P Q T J K : Finset ℤ}

/-- Value at 647 and slope. All the combinatorial mass bounds
are affine in the size of the ground. -/
structure Line where
  base : ℕ
  slope : ℕ

def Line.atN (a : Line) (n : ℕ) := a.base+a.slope*(n-647)

def Line.fits (a b : Line) := decide (a.base≤b.base ∧ a.slope≤b.slope)

def add (a b : Line) : Line := ⟨a.base+b.base,a.slope+b.slope⟩
def R (i j : ℕ) : Line := ⟨rows 647 i j,i*j⟩
def D (u p q j : ℕ) := add (R j u) (R (p-j) (q-j))
def meetCost (m b j : ℕ) := add (add (D m b b j) (R 1 1)) (R 1 1)
def divide (m b j k : ℕ) := add (D m j m k) (R (b-j) (b-j))
def petal (m j : ℕ) := add (R 1 m) (D (m-2) (m-2) (m-2) (j-1))

def dense (m : ℕ) : Line := if m=16 then ⟨133188,188⟩ else ⟨173196,246⟩
def middle (m : ℕ) : Line := if m=16 then ⟨140668,199⟩ else ⟨182023,259⟩
def light (m : ℕ) : Line := if m=16 then ⟨149456,212⟩ else ⟨192133,274⟩
def rigid (m : ℕ) : Line := if m=16 then ⟨151979,215⟩ else ⟨194708,277⟩
def layer (m : ℕ) : Line := if m=16 then ⟨160662,228⟩ else ⟨204682,292⟩

theorem Line.le {a b : Line} (n : ℕ) (h : a.fits b=true) : a.atN n≤b.atN n := by
  obtain ⟨x,y⟩ := of_decide_eq_true h
  exact Nat.add_le_add x (Nat.mul_le_mul_right _ y)

theorem add_at (a b : Line) (n : ℕ) : (add a b).atN n=a.atN n+b.atN n := by
  unfold Line.atN add
  dsimp only
  ring

theorem row_at (lo : 647≤N) {a b : ℕ} (sm : a≤18) : (R a b).atN N=rows N a b := by
  have mul : a.choose 2*b≤a*(b*(647+41)+318) := by
    rw [Nat.choose_two_right]
    have f : a*(a-1)/2≤a*(647+41) :=
      (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (by omega))
    exact (Nat.mul_le_mul_right b f).trans (by nlinarith)
  unfold Line.atN R rows
  dsimp only
  rw [add_comm (_ - _) _,←Nat.add_sub_assoc mul]
  congr 1
  have eq := Nat.sub_add_cancel lo
  nlinarith only [congrArg (fun z => a*b*z) eq]

theorem pair_at (lo : 647≤N) {p q j u : ℕ} (sm : p≤18) (sj : j≤18) :
    (D u p q j).atN N=joint N u p q j := by
  unfold D joint
  rw [add_at,row_at lo sj,row_at lo (by omega : p-j≤18)]

theorem near_at (lo : 647≤N) {b j : ℕ} (sm : b≤18) (sj : j≤18) :
    (meetCost m b j).atN N=joint N m b b j+rows N 1 1+rows N 1 1 := by
  unfold meetCost
  rw [add_at,add_at,pair_at lo sm sj,row_at lo (by decide : 1≤18)]

theorem split_at (lo : 647≤N) {b j k : ℕ} (sm : b≤18) (sj : j≤18) (sk : k≤18) :
    (divide m b j k).atN N=joint N m j m k+rows N (b-j) (b-j) := by
  unfold divide
  rw [add_at,pair_at lo sj sk,row_at lo (by omega : b-j≤18)]

theorem petal_at (lo : 647≤N) {j : ℕ} (sm : m≤18) (sj : j≤18) :
    (petal m j).atN N=rows N 1 m+joint N (m-2) (m-2) (m-2) (j-1) := by
  unfold petal
  rw [add_at,row_at lo (by decide : 1≤18),pair_at lo (by omega : m-2≤18) (by omega : j-1≤18)]

/-- Check only intersection sizes, with no loop over the grounds. -/
def audit (m : ℕ) := (List.range' 1 (m-1)).all fun j =>
  (decide (m-5<j) || (meetCost m (m-2) j).fits (dense m)) &&
  (decide (j<4 ∨ m-3<j) || (petal m j).fits (dense m)) &&
  (decide (j<2 ∨ m-3<j) || (petal m j).fits (middle m)) &&
  (decide (m-3<j) || (D m (m-1) (m-1) j).fits (light m)) &&
  (decide (m-3<j) || (meetCost m (m-1) j).fits (rigid m)) &&
  (decide (j<2 ∨ m-2<j) || (D m m m j).fits (layer m)) &&
  (decide (m-2≤j) || (divide m (m-1) (m-2) j).fits (light m)) &&
  (decide (j<3 ∨ m-2<j) || (List.range' 1 (j-1)).all fun k => (divide m m j k).fits (rigid m))

theorem audit_ok (atCut : m=16 ∨ m=18) : audit m=true := by
  rcases atCut with rfl|rfl <;> decide +kernel

structure Rates (N m j : ℕ) : Prop where
  two : j≤m-5 → joint N m (m-2) (m-2) j + rows N 1 1 + rows N 1 1≤(dense m).atN N
  big : 4≤j → j≤m-3 → rows N 1 m+joint N (m-2) (m-2) (m-2) (j-1)≤(dense m).atN N
  mid : 2≤j → j≤m-3 → rows N 1 m+joint N (m-2) (m-2) (m-2) (j-1)≤(middle m).atN N
  low : j≤m-3 → joint N m (m-1) (m-1) j≤(light m).atN N
  repeated : j≤m-3 → joint N m (m-1) (m-1) j + rows N 1 1 + rows N 1 1≤(rigid m).atN N
  inner : 2≤j → j≤m-2 → joint N m m m j≤(layer m).atN N
  short : j<m-2 → joint N m (m-2) m j + rows N 1 1≤(light m).atN N
  split : 3≤j → j≤m-2 → ∀ k, 1≤k → k<j →
    joint N m j m k + rows N (m-j) (m-j)≤(rigid m).atN N

theorem rates {j : ℕ} (lo : 647≤N) (atCut : m=16 ∨ m=18) (pos : 1≤j) (lt : j<m) : Rates N m j := by
  have check := List.all_eq_true.mp (audit_ok atCut) j (List.mem_range'_1.mpr ⟨pos,by omega⟩)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩ := check
  have sm : m≤18 := by omega
  have sj : j≤18 := by omega
  have p : m-2≤18 := by omega
  have q : m-1≤18 := by omega
  constructor
  · intro x
    have v := Line.le N (a.resolve_left (by omega))
    rw [near_at lo p sj] at v
    exact v
  · intro x y
    have v := Line.le N (b.resolve_left (by omega))
    rw [petal_at lo sm sj] at v
    exact v
  · intro x y
    have v := Line.le N (d.resolve_left (by omega))
    rw [petal_at lo sm sj] at v
    exact v
  · intro x
    have v := Line.le N (e.resolve_left (by omega))
    rw [pair_at lo q sj] at v
    exact v
  · intro x
    have v := Line.le N (f.resolve_left (by omega))
    rw [near_at lo q sj] at v
    exact v
  · intro x y
    have v := Line.le N (g.resolve_left (by omega))
    rw [pair_at lo sm sj] at v
    exact v
  · intro x
    have v := Line.le N (h.resolve_left (by omega))
    rw [split_at lo q p sj,show m-1-(m-2)=1 by omega] at v
    exact v
  · intro x y k l r
    have v := Line.le N (List.all_eq_true.mp (i.resolve_left (by omega)) k
      (List.mem_range'_1.mpr ⟨l,by omega⟩))
    rw [split_at lo sm sj (by omega : k≤18)] at v
    exact v

end JSP233.GradeBlock
