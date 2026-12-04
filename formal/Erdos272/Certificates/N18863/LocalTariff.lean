module

public import Erdos272.Arithmetic.N19016.Tariffs

@[expose] public section
namespace JSP233.LocalTariff
open PopulationTariff20258 PopulationPrice20258 PopulationFloors20258 NaturalPopulation20258
open WindowCertificate
set_option autoImplicit false

/-- Rows which can contribute to a member with at least this many sites. -/
def active (z : ℕ) (t : Table) : Table := t.filter (fun x => match x.1 with
  | .marks _ _ u _ => decide (z≤u)
  | .overlap v .. => decide (z≤v))

private theorem grant_active {z s : ℕ} (hi : z≤s) (t : Table) (e : ℕ) :
    grant (active z t) s e=grant t s e := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    obtain ⟨r,w⟩ := row
    cases r with
    | marks l k u cl =>
      by_cases live : z≤u
      · simpa [active,grant,live] using congrArg (w*(Test.marks l k u cl).grant s e + ·) ih
      · have off : ¬s≤u := by omega
        simpa [active,grant,live,Test.grant,Test.applies,off] using ih
    | overlap v a h b =>
      by_cases live : z≤v
      · simpa [active,grant,live] using congrArg (w*(Test.overlap v a h b).grant s e + ·) ih
      · have off : ¬s≤v := by omega
        simpa [active,grant,live,Test.grant,Test.applies,off] using ih

/-- Reuse every original large-size floor. Only the affected initial sizes need new checks. -/
def revise (p : Plan) (head : ℕ) (table : Table) : Plan := {p with head, table}

/-- Consecutive size columns, indexed from the first modified size. -/
def columns (first : ℕ) (ranges : List (Option (ℕ × ℕ))) (v : ℕ) : Option (ℕ × ℕ) :=
  if first≤v then (ranges[v-first]?).join else none

/-- Narrow each intersection interval while keeping its original weight and core lower bound. -/
def clip (bounds : ℕ → Option (ℕ × ℕ)) (t : Table) : Table := t.map (fun row =>
  match row with
  | (.overlap v a h b, w) => match bounds v with
    | some (lo, hi) => (.overlap v a (max h lo) (min b hi), w)
    | none => row
  | _ => row)

theorem valid {p : Plan} (original : p.Valid) {head z : ℕ} {table : Table}
    (lower : head≤p.head) (same : active z p.table=active z table)
    (small : Window (revise p head table) [] p.minimum (z-1)) :
    (revise p head table).Valid := by
  obtain ⟨four,order,top,stop,scale,tall,tail,cells⟩ := original
  refine ⟨four,order,top,stop,scale,lower.trans tall,fun i => lower.trans (tail i),?_⟩
  intro i j
  let s := p.minimum+i.val
  change p.scale*head≤p.scale*IndividualPrice20258.value s (j.val+1)+grant table s (j.val+1)
  by_cases big : z≤s
  · rw [←grant_active big table,←same,grant_active]
    · exact (Nat.mul_le_mul_left p.scale lower).trans (cells i j)
    · exact big
  · have mark := small s (Nat.le_add_right ..) (by omega) j
    change cell (revise p head table) [] _ s (j.val+1) at mark
    unfold cell at mark
    split at mark
    · simpa [revise,extra] using mark.2
    · exact mark

end JSP233.LocalTariff
