# Erdős problem 272 — partial results

Author: **Li Xiang**.

This project studies families of distinct subsets of `{1, …, N}` whose intersections of **distinct** members are nonempty arithmetic progressions. Singletons and pairs count as arithmetic progressions. The members themselves need not be progressions.

If `v(N)` is the maximum size of such a family, the conjectured value is

$$
v(N)=\binom{N}{2}+1+\left\lfloor\frac{N-1}{4}\right\rfloor.
$$

The problem is [Erdős #272](https://www.erdosproblems.com/272), also listed as JSP-000233 in the [Justin Sun Prize](https://github.com/TheJustinSunPrize/awards).

## Results in this repository

**Theorem.** Let $N\ge290$ be an integer. Among all families $\mathcal F$ of distinct subsets of $[N]=\{1,\ldots,N\}$ such that $A\cap B$ is a nonempty arithmetic progression for every pair of distinct members $A,B\in\mathcal F$, the maximum possible cardinality is

$$
\max |\mathcal F|=\binom{N}{2}+1+\left\lfloor\frac{N-1}{4}\right\rfloor.
$$

Singletons and two-element sets count as arithmetic progressions. Every such family satisfies this upper bound, and for every $N\ge290$ a family attaining equality exists.

The following table gives the individual results, their ranges, and the corresponding Lean declarations.

| Result | Scope | Entry |
|---|---|---|
| Szabó's matching construction | Every `N ≥ 1` | `lower_bound` |
| Exact value in the form used by the paper | Every `N ≥ 290` | `paper_exact_value` |
| Formal upper bound and exact value | Every `N ≥ 290` | `upper_bound`, `exact_value` |
| Existence of an attaining optimal family | Every `N ≥ 290` | `optimal_family` |

All five public theorems are in [formal/PublicResults.lean](formal/PublicResults.lean), in namespace `JSP233.PublicResults`. The six problem definitions are written directly in that file. Their correspondence with the internal model is checked by Lean through definitional equality.

The [paper](paper/erdos272.pdf), its [LaTeX source](paper/erdos272.tex) and the [Lean proof](formal/Erdos272/Global/N290/Global290.lean) cover the same range. Section 6 explains the extension from 736 to 290. The [formal proof guide](formal/README.md#the-extension-to-290) links each interval of ground sizes to its proof.

At the lower endpoint the proof completes an auxiliary family of intervals through a common point. Every added interval lies inside an existing one. This preserves both the covered triples and the union of the intervals through each point. The two counts together settle the last 16 pairs of ground size and cut size.

The upper bound here makes no assumption about `1 ≤ N < 290`. For smaller cases, [issue #2](https://github.com/lixiang90/Erdos272/issues/2) reports a search at 13, and a [follow-up](https://github.com/lixiang90/Erdos272/issues/2#issuecomment-7649347326) reports values at 14 and 15. Those computations are separate from the Lean proof in this repository.

## Dated formalization milestones

The dates below use UTC+8 and record completed formal checks of the original problem. The numerical threshold is the start of the proved infinite range.

| Date | Proved range | Toolchain and milestone |
|---|---|---|
| 2026-10-31 | `N ≥ 642498` | Initial public release, Lean and mathlib 4.35.0 |
| 2026-11-08 | `N ≥ 291012` | Research development, Lean 4.32.2 |
| 2026-11-08 | `N ≥ 250262` | Research development, Lean 4.32.2 |
| 2026-11-08 | `N ≥ 243614` | Research development, Lean 4.32.2 |
| 2026-11-08 | `N ≥ 233811` | Research development, Lean 4.32.2 |
| 2026-11-09 | `N ≥ 200000` | Mixed-source proof and public migration to Lean and mathlib 4.35.0 |
| 2026-11-25 | `N ≥ 19227` | First-cut certificates and common-root recovery checked on Lean 4.35.0 |
| 2026-12-04 | `N ≥ 19016` | Compressed affine window certificates and a shared recovery proof, checked on Lean and mathlib 4.35.0 |
| 2026-12-04 | `N ≥ 18979` | Rooted packing for short members and endpoint certificates for the first sparse cut, checked on Lean and mathlib 4.35.0 |
| 2026-12-04 | `N ≥ 18863` | Two-transversal intersection savings and revised population certificates, checked on Lean and mathlib 4.35.0 |
| 2026-12-05 | `N ≥ 18818` | A fixed-length progression bound and a sharper population bound at cut 49, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 18730` | Revised intersection estimates at cuts 50 and 53 and a first-hit bound for cuts up to 42, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 18648` | Disjoint trimmed cores at a shared exterior point, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 18000` | Weighted two-point bound and a sharper common-root argument, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 15853` | Dense families, a two-stage width estimate and shared certificates, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 13906` | A stronger dense family lemma and a shorter bound on the combined width, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 13000` | Divisor bounds for two fixed points and a refined density estimate, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 12000` | Prime power bounds for two fixed points and counting from both endpoints, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 11000` | Short arithmetic cores, step classes and a sharper root recovery, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 10000` | Spacing of possible sites and endpoint counts at a common root, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 9000` | Harmonic sums over the endpoint gap and size bounds for individual marking estimates, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 8500` | Fixed-step endpoint counts and a uniform bound for small step classes, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 8000` | Joint exterior counts at steps d and 2d, and orientation after restoring rooted members, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 7500` | Two-factor cancellation in anchor coordinates and a root-dependent bound during restoration, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 7000` | Three-core overlap at steps d and 2d, and an improved totient bound when a small prime is missing, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 6500` | Parity-corrected core counts, intersecting transversals and matched endpoint rows, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 6000` | Short transversals pay for deficits and the mark estimates use the actual core length, checked on Lean and mathlib 4.35.0 |
| 2026-12-12 | `N ≥ 5600` | Joint divisibility restricts the anchor grids and narrow endpoint strips control step two, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 5000` | Missing grid points bound the number of nonprogression traces, and joint endpoint estimates give density above 68%, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 4500` | Primitive sites reduce the cost of each pair of anchors, and private points restore the omitted members, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 4000` | Long intervals restrict marked points and consecutive rows supply the matching, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 3400` | Interval coverage controls marked points and a sharper totient estimate supplies the matching, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 3000` | Even steps improve the density estimate and a single rectangle bounds the loss of coprime pairs, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 2600` | Totient sums improve the surplus of coprime pairs and reduce the short matching check to 65 row indices, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 2300` | Clipping the windows reduces the short matching check to 14 possible right endpoints and eliminates the longest extent by completing a square, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 2100` | Exclusive events at the same divisor improve the cut bound, and a monotone sum of row errors sharpens the common-root estimate, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 2000` | A one-step injection on each side of a mark sharpens the coverage estimate, and vanishing Möbius terms sharpen the common-root estimate, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1900` | Pairing opposite Möbius coefficients reduces the rounding error in even rows, and a second density estimate at step two makes every root-avoiding progression an interval, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1800` | A shared core point in each short residue class reduces the count of exterior incidences. A step-five estimate and a sharper harmonic bound handle the common root, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1700` | Minimizing the last point of a union of cores reduces the incidence bound. A divisibility estimate at the upper endpoint sharpens the common-root argument, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1600` | Averaging the charges for five exceptional distances improves the pair estimate. Truncating a sum of squares and bounding reciprocal divisor sums sharpens the common-root estimate, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1500` | Short transversals sharpen the cut bounds. Two successive density estimates reduce the number of omitted members in the common-root case, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1460` | Rectangle counts sharpen the progression bounds. A cubic inequality controls the cost of short cores, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1420` | Joint boundary counts and two groups of length marks sharpen the upper bound, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1360` | Step widths and a stronger triple count lower the threshold, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1310` | A second cutoff and divisor sums for endpoints lower the threshold, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1264` | Symmetry of coprime pairs and a correction for skipped points, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1200` | A translated triangle bound, exterior points and residue class counts, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1160` | Disjoint blocks of progressions and a sharper boundary estimate, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1120` | Joint transversal counts and bounds for all even steps, checked on Lean and mathlib 4.35.0 |
| 2026-12-13 | `N ≥ 1095` | Root incidence and integer triangle bounds, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 1050` | Intersection bounds and short-interval counts, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 1000` | Interval coverage and endpoint counts, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 950` | Overlap of progression cores and interval endpoint bounds, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 900` | Available sites beyond fixed points and residue classes modulo 2 and 3, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 850` | Divisibility chains for missing steps and excluded lengths at an endpoint, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 800` | Private pairs on arithmetic traces and monotonicity in the step size, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 775` | Lattice lines and a shared allowance for each short step, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 764` | Shorter endpoint counts and a width-dependent error term, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 750` | One-sided exterior counts and a length bound for the larger steps, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 736` | Triples with two exterior points and bounds on both sides of a common point, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 724` | Distinct exterior sites for two fixed points and a sharper estimate for short progressions, checked on Lean and mathlib 4.35.0 |
| 2026-12-14 | `N ≥ 712` | Triple counts from missing lattice sites and an endpoint correction at a common point, checked on Lean and mathlib 4.35.0 |
| 2026-12-15 | `N ≥ 710` | Prime multiples in exterior prefixes and a linear bound on triples in omitted members, checked on Lean and mathlib 4.35.0 |
| 2026-12-15 | `N ≥ 707` | Two successive first intersections and an earlier common interval estimate, checked on Lean and mathlib 4.35.0 |
| 2026-12-15 | `N ≥ 704` | A shorter transversal for both classes and a bound on triples through a common point, checked on Lean and mathlib 4.35.0 |
| 2026-12-15 | `N ≥ 699` | Short intervals within an existing triple shadow and a sharper degree bound, checked on Lean and mathlib 4.35.0 |
| 2026-12-31 | `N ≥ 290` | Short crooked prefixes, weighted counts of exterior points and two uses of interval completion, checked on Lean and mathlib 4.35.0 |

## Check the proofs

Install [elan](https://github.com/leanprover/elan) and run the following commands.

```sh
git clone https://github.com/lixiang90/Erdos272.git
cd Erdos272/formal
lake exe cache get
lake build
lake env lean tests/N290.lean
```

The project uses **Lean 4.35.0** and **mathlib v4.35.0**. Exact dependency commits are pinned in [formal/lake-manifest.json](formal/lake-manifest.json).

The public entry prints the theorem types and their axiom dependencies. The proofs use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Finite arithmetic certificates are checked by Lean's kernel.

For a serial build, run `lake env python check_public.py` from the formal directory after fetching the mathlib cache. It runs one Lean process with one thread at a time. See the formal proof guide for the memory option.

## Layout

```text
paper/
  erdos272.tex, erdos272.pdf    English paper and compiled PDF
formal/
  PublicResults.lean           Definitions and public theorem statements
  Erdos272/
    Foundation/, Core/         Finite-set model and basic structural facts
    Construction/              Szabó's construction and the extremal value
    Staircase/, Capacity/      Common-point counting
    Counting/, Geometry/       Private pairs and endpoint geometry
    Traces/, Retention/        Deletion, long traces, and restoration
    Resources/, Arithmetic/   Joint counts and exact arithmetic certificates
    Certificates/             Finite proof data
    Global/                   Assembly of the universal upper bounds
    Global/N290/              Assembly for all N ≥ 290
    Graded/N290/, N294/       Interval completion and the terminal cuts
    Graded/N310/, N318/       Truncated defect estimates
    Graded/N339/, N365/       Congruences and shorter prefixes
    Graded/N400/              Density, cuts and weighted counts
    */N699/                   Short intervals and first-hit counts
    */N704/                   Triples through a common point
    */N707/                   Two successive intersections
    */N710/                   Exterior prefixes
    */N712/                   Missing lattice sites and triple counts
    */N724/                   Exterior sites on both sides of two fixed points
    */N736/                   Triples with two exterior points
    */N750/                   Exterior counts and length bounds
    */N764/                   Interval endpoints and width
    */N775/                   Lattice lines and short steps
    */N800/                   Private pairs and step weights
    */N850/                   Divisibility chains and endpoint lengths
    */N900/                   Reachable sites and residue classes
    */N950/                   Overlap and endpoint bounds
    */N1000/                  Interval coverage and adjacent endpoints
    */N1050/                  Intersection bounds and short intervals
    */N1095/                  Root incidence and integer triangle bounds
    */N1120/                  Joint cuts and even steps
    */N1160/                  Disjoint blocks and boundary estimates
    */N1200/                  Translated triangles and exterior sites
    */N1264/                  Coprime counts and transversal bounds
    */N1310/                  Two cutoffs and endpoint counts
    */N1360/                  Step widths and triple counts
    */N1420/                  Boundary counts, two length thresholds
    */N1460/                  Endpoint rectangles and a cubic bound
    */N1500/                  Short transversals and two density bounds
    */N1600/                  Five exceptional distances between anchors
    */N1700/                  Earliest right endpoint of a union of cores
    */N1800/                  Long cores in a residue class
    */N1900/                  Pairing divisors in an even row
    */N2000/                  Separate counts on the two sides of a mark
    */N2100/                  Incompatible divisor events
    */N2300/                  Clipped windows
    */N2600/                  Totient sums on staircases
    */N3000/                  Even steps and surplus pairs
    */N3400/                  Interval coverage and coprime pairs
    */N4000/                  Long intervals and pooled rows
    */N4500/                  Primitive sites and interval boundaries
    */N5000/                  Gaps in shared progressions
    */N5600/                  Compatible denominators
    */N6000/                  Short transversals
    */N6500/                  Parity sieve and row matching
    */N7000/                  Three-core overlap
    */N7500/                  Cancellation and root savings
    */N8000/                  Pairing arithmetic steps
    */N8500/                  Rooted endpoint counts
    */N9000/                  Endpoint gaps
    */N10000/                 Spacing bounds
    */N11000/                 Short core estimates
    */N12000/                 Prime power bounds
    */N13000/                 Divisor bounds
    */N13906/                 Fringe estimates
    */N15853/                 Dense families
    */N18000/                 Weighted two-point bound
    */N18648/                 Shared exterior points at a fixed common difference
    */N18730/                 Revised population bounds at cuts 49, 50 and 53
    */N18818/                 The 41-point progression layer and cut-49 bound
    */N18863/                 Intersection savings and earlier population certificates
    */N18979/                 Rooted packing and the preceding assembly
    */N19016/                 Affine window certificates and common-root recovery
    */N19227/                 Previous assembly and finite certificates below 20258
    */N20258/                 First-cut certificates and common-root recovery
    */N200000/                Mixed-source certificates for the prior bound
    */N233811/, */N243614/     Intermediate source and recovery windows
    */N250262/, */N291012/     Supporting finite-window certificates
```

See [formal/README.md](formal/README.md) for a reading route through the proof.

## Build the paper

Use the following commands with a standard TeX distribution.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error erdos272.tex
pdflatex -interaction=nonstopmode -halt-on-error erdos272.tex
```

## Attribution and collaboration

The lower construction is due to Tibor Szabó. The common-point, private-pair, and staircase methods are developed in Zhanfu Yang's [preprint](https://arxiv.org/abs/2607.23004v1). The structural route also draws on work by J. Kohlmeyer and L. Kruer; the paper gives a fixed source reference. Research, coding, and review included AI assistance.

**Contributions that close the remaining finite gap are welcome. If you build on these results, please acknowledge this project, the earlier authors, and each contributor's specific work. Please contact the project through a GitHub issue to coordinate a joint application for the Justin Sun Prize.**

When reporting a new bound, state whether it is a mathematical argument, an independently checked computation, or a complete Lean theorem, and provide reproducible evidence for that scope.
