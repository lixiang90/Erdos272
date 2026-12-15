module

public import Erdos272.Counting.N710.ShortCost

@[expose] public section
namespace JSP233.ShortCost
open ReachCost (whole Good enrich split_cost)
open SpikeWeight (extra)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- All changed peaks have the form 2^i 3^j r with r = 5 or 7. Split only these two
prime powers and leave the two divisors of r to the kernel. -/
private theorem exceptional (i j r : ℕ) (h2 : ¬2∣r) (h3 : ¬3∣r) {g v : ℕ} (eq : g=2^i*(3^j*r))
    (ok : whole g r (enrich (enrich (fee 720) 2 i) 3 j)≤v) : bill 720 g≤v := by
  have odd : ¬2∣3^j*r := by
    intro h
    rcases (Nat.prime_two.dvd_mul.mp h) with a|a
    · exact (show ¬2∣3 by decide) (Nat.prime_two.dvd_of_dvd_pow a)
    exact h2 a
  change whole g g (fee 720)≤v
  calc
    _ = whole g (2^i*(3^j*r)) (fee 720) := congrArg (fun m => whole g m (fee 720)) eq
    _ ≤ _ := split_cost Nat.prime_two odd g i (growing _)
    _ ≤ _ := split_cost Nat.prime_three h3 g j (ReachCost.grow (growing _) _ _)
    _ ≤ v := ok

def peaks : List (ℕ × ℕ) := [(120,36),(60,25),(240,14),(180,15),(168,1)]

theorem uniform {g : ℕ} (pos : 0<g) (cap : g≤719) :
    bill 720 g ≤ 59+extra g peaks := by
  by_cases a : g=120
  · subst g; exact exceptional 3 1 5 (by decide) (by decide) rfl (by decide +kernel)
  by_cases b : g=180
  · subst g; exact exceptional 2 2 5 (by decide) (by decide) rfl (by decide +kernel)
  by_cases c : g=240
  · subst g; exact exceptional 4 1 5 (by decide) (by decide) rfl (by decide +kernel)
  by_cases d : g=360
  · subst g; exact exceptional 3 2 5 (by decide) (by decide) rfl (by decide +kernel)
  by_cases e : g=168
  · subst g; exact exceptional 3 1 7 (by decide) (by decide) rfl (by decide +kernel)
  have old := (monotone (by decide : 720≤735) g).trans (FlankCost.uniform pos (by omega))
  simpa [extra,peaks,FlankCost.peaks,a,b,c,d,e] using old

#print axioms uniform
end
end JSP233.ShortCost
