module

public import Erdos272.Counting.N18648.StrideBudget
public import Erdos272.Certificates.N18863.OverlapWindow

@[expose] public section
namespace JSP233.StrideWindow
open StarCompletion PrivatePairExistence SourceBridge208 IntrinsicTriples208
open PopulationTariff20258 PopulationPrice20258 PopulationBands20258
open scoped Classical BigOperators
set_option autoImplicit false

def saving (n : ℕ) : Test → ℕ
  | .marks l k _ false => second n (l-1-k) k * rebate n (l-1-k) k
  | _ => 0

/-- The public charge counts the same marks. Subtract the saving before
rounding the bill, without changing any of the individual grant proofs. -/
private theorem saved {N n m L : ℕ} {F A : Finset (Finset ℤ)} (r : Test)
    (hi : N≤n) (two : 2≤N) (room : m+1≤N) (legal : Legal (Ground N) F) (sub : A⊆F)
    (omits : ∀ x∈Ground N,∃ S∈CrookedMembers F,x∉S ∧ S.card≤m)
    (many : L*(N-2)<(CrookedMembers F).card) (valid : r.Valid m L) :
    (∑ S∈A,r.grant S.card (Defect S))+saving n r≤r.cost n := by
  have prior := test_bound r hi two room legal sub omits many valid
  cases r with
  | overlap => exact prior
  | marks l k top closed =>
    cases closed with
    | true => exact prior
    | false =>
      let G := A.filter (fun S => l≤S.card ∧ S.card≤top ∧ Defect S≤k)
      have inside : G⊆F := (Finset.filter_subset _ _).trans sub
      have padded : Legal (Ground n) G := by
        refine ⟨?_,fun S hs T ht => legal.2 S (inside hs) T (inside ht)⟩
        intro S hs x hx
        obtain ⟨lo,up⟩ := (mem_ground N x).mp (legal.1 S (inside hs) hx)
        exact (mem_ground n x).mpr ⟨lo,up.trans (by exact_mod_cast hi)⟩
      change k+2≤l at valid
      have result := improved (a:=l-1-k) (k:=k) (top:=top) padded (by omega)
        (fun S hs => by have := (Finset.mem_filter.mp hs).2.1; omega)
        (fun S hs => (Finset.mem_filter.mp hs).2.2.1)
        (fun S hs => (Finset.mem_filter.mp hs).2.2.2)
      simp only [Test.grant,Test.unit,Test.applies,←Finset.sum_filter]
      exact result

def discount (n : ℕ) (t : Table) := (t.map (fun (r,w) => w*saving n r)).sum

private theorem ledger {N n m L : ℕ} {F A : Finset (Finset ℤ)} (t : Table)
    (hi : N≤n) (two : 2≤N) (room : m+1≤N) (legal : Legal (Ground N) F) (sub : A⊆F)
    (omits : ∀ x∈Ground N,∃ S∈CrookedMembers F,x∉S ∧ S.card≤m)
    (many : L*(N-2)<(CrookedMembers F).card) (valid : ∀ z∈t,z.1.Valid m L) :
    (∑ S∈A,grant t S.card (Defect S))+discount n t≤cost t n := by
  induction t with
  | nil => simp [grant,discount,cost]
  | cons row t ih =>
    obtain ⟨r,w⟩ := row
    have left := Nat.mul_le_mul_left w (saved r hi two room legal sub omits many (valid (r,w) (List.mem_cons_self ..)))
    have right := ih (fun z hz => valid z (List.mem_cons_of_mem _ hz))
    rw [Nat.mul_add] at left
    simp only [grant,discount,cost,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
      ←Finset.mul_sum] at right ⊢
    omega

theorem family {N n m L v : ℕ} {A F : Finset (Finset ℤ)} {p : Plan} (valid : p.Valid)
    (hi : N≤n) (cap : N≤2^18) (two : 2≤N) (room : m+1≤N) (legal : Legal (Ground N) F)
    (sub : A⊆CrookedMembers F) (large : ∀ S∈A,p.minimum≤S.card)
    (omits : ∀ x∈Ground N,∃ S∈CrookedMembers F,x∉S ∧ S.card≤m)
    (many : L*(N-2)<(CrookedMembers F).card) (tests : ∀ r∈p.table,r.1.Valid m L)
    (fee : cost p.table n-discount n p.table≤p.scale*v) : p.head*A.card≤(∑ S∈A,(Pool S).card)+v := by
  classical
  obtain ⟨four,ok,top,positive,scale,tall,tail,cell⟩ := valid
  have inside : A⊆F := sub.trans (Finset.filter_subset _ _)
  have pay (S : Finset ℤ) (hs : S∈A) : p.scale*p.head≤p.scale*(Pool S).card+grant p.table S.card (Defect S) := by
    have sz := large S hs
    have bad := (Finset.mem_filter.mp (sub hs)).2
    have ground := legal.1 S (inside hs)
    by_cases low : S.card≤p.top
    · let i : Fin (p.top+1-p.minimum) := ⟨S.card-p.minimum,by omega⟩
      have si : p.minimum+i.val=S.card := by dsimp only [i]; omega
      by_cases high : p.stop≤Defect S
      · have unit := tail i
        rw [si] at unit
        exact (Nat.mul_le_mul_left _ (unit.trans (IndividualPrice20258.physical_le (by omega) (by omega) high))).trans
          (Nat.le_add_right ..)
      have pos := MixedCore200000.crooked_defect_positive (by omega : 2≤S.card) bad
      let j : Fin (p.stop-1) := ⟨Defect S-1,by omega⟩
      have mark := cell i j
      rw [si,show j.val+1=Defect S by dsimp only [j]; omega] at mark
      exact mark.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (IndividualPrice20258.actual cap ground bad (by omega) (by omega))) _)
    · have unit := UniformCardPool20258.pool_floor cap ground bad (by omega : 4≤p.top+1)
        (by omega) (by omega) tall
      exact (Nat.mul_le_mul_left _ unit).trans (Nat.le_add_right ..)
  have paid := Finset.sum_le_sum pay
  have amount := ledger p.table hi two room legal inside omits many tests
  have spent : (∑ S∈A,grant p.table S.card (Defect S))≤p.scale*v := by omega
  refine Nat.le_of_mul_le_mul_left ?_ scale
  calc
    _ = A.card*(p.scale*p.head) := by ring
    _ = ∑ _S∈A,p.scale*p.head := by simp
    _ ≤ _ := paid
    _ = p.scale*(∑ S∈A,(Pool S).card)+∑ S∈A,grant p.table S.card (Defect S) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := (Nat.add_le_add_left spent _).trans_eq (Nat.mul_add ..).symm

end JSP233.StrideWindow
