# Reading the formal proof

Start with [PublicResults.lean](PublicResults.lean). It defines the ground set, nonempty arithmetic progressions, legal families, the proposed bound, all legal families and their maximum size. Only the intersections of **distinct** members must be progressions. The four results `upper_bound`, `exact_value`, `optimal_family` and `paper_exact_value` assume `290 ≤ N`. The construction `lower_bound` holds for every positive `N`.

## The extension to 290

[Global290.lean](Erdos272/Global/N290/Global290.lean) proves `JSP233.GradeWindow.upper_bound` for the original family. Section 6 of the [paper](../paper/erdos272.pdf) follows this argument. The proof assumes neither a common point nor any smaller instance of the conjecture. The public definitions are definitionally equal to the internal ones.

| Ground sizes | Main proof | What to check |
|---|---|---|
| 290–293 | [GradeZoneRun.upper](Erdos272/Graded/N290/GradeZoneBand.lean) | Use the same intervals in the triple and exterior-point estimates. |
| 294–317 | [GradeSquareRun.upper](Erdos272/Graded/N294/GradeSquareBand.lean) | Combine the [reduction through 317](Erdos272/Graded/N310/GradePeakBand.lean) with an endpoint count through 309. |
| 318–338 | [GradeTwinRun.upper](Erdos272/Graded/N318/GradeTwinBand.lean) | Mix truncations at three and five exterior points, then treat cuts 12 and 13. |
| 339–364 | [GradeCentreRun.upper](Erdos272/Graded/N339/GradeCentreBand.lean) | Use congruences inside a long interval to bound successive hits. |
| 365–399 | [GradeWindow.below](Erdos272/Global/N290/Global290.lean) | Test the prefix through size 30. Without a common point only cuts 9 through 20 remain. |
| 400–698 | [GradeWindow.common_upper](Erdos272/Graded/N400/GradeCommon.lean) and [GradeWindow.no_common_upper](Erdos272/Global/N290/Global290.lean) | Test the prefix through size `⌊N/12⌋`. Either raise the minimum size of an avoiding member or bound the first empty intersection. |
| 699 and above | [CenterWindow.upper_bound](Erdos272/Global/N699/Global699.lean) | Apply the earlier proof, described below. |

### How the common-point argument works

Call a member *crooked* if it is not a progression. Test whether the crooked members of size at most `b` share a point `c`. Below 400 the [prefix sizes](Erdos272/Graded/N365/GradeBelowTable.lean) are 24, 26, 27 and 30 on the ranges 290–293, 294–309, 310–338 and 339–399 respectively. The point need only be common to this prefix.

Suppose a legal family exceeds the proposed bound. [GradeDense](Erdos272/Graded/N400/GradeDense.lean) forces a member avoiding each point and having size strictly below `0.58N` on 290–399 or `0.56N` on 400–698. The argument at a common point works in the other direction. A member of size `s` avoiding `c` bounds the number of crooked members through `c` by `s(N−2)−s(s−1)/2`. Short progressions through `c` must also meet that member. [GradeBelow.budget](Erdos272/Graded/N365/GradeBelowShadow.lean) keeps the private triples from the crooked members when removing the short progressions. This yields the initial length bound even when the avoiding member is a progression.

After reflecting the ground if needed, the endpoint estimates increase the lower bound on the size of **all** avoiding members. The four iterations are [290–338](Erdos272/Graded/N318/GradeChartRun.lean), [339–364](Erdos272/Graded/N339/GradeRingRun.lean), [365–399](Erdos272/Graded/N365/GradeBelowRun.lean) and [400–698](Erdos272/Graded/N400/GradeRun.lean). For example, on 400–698 the successive strict bounds, in thousandths of `N`, are 84, 116, 160, 239, 325, 410, 466, 528 and 560.

### How to trace the first empty intersection

If the test fails, take the first size `m` at which the crooked prefix has empty intersection. Every point is missed by a member of size at most `m`. Such a member meets every member of the family. Its points can be ordered to count each set by the first point it hits.

* On 400–698, [GradeRange.interval](Erdos272/Graded/N400/GradeNarrow.lean) gives `7 ≤ m ≤ 23`. It also forces more than `N+1` crooked members of one size between `m` and 23 to miss the common point of the preceding prefix. [GradeWindow.middle_excluded](Erdos272/Global/N290/Global290.lean) eliminates all these cuts.
* On 290–399, [GradeBelow.alternatives](Erdos272/Graded/N365/GradeBelowBranch.lean) gives 2,365 candidate pairs `(N,m)`. [GradeBelow.window](Erdos272/Graded/N365/GradeBelowWindow.lean) reduces this to 1,585. The conversion to a sparse cut requires `12m ≤ N` and is made only when that inequality holds.
* On 290–364, [GradeReach.reduce](Erdos272/Graded/N339/GradeReachBand.lean) and [GradeArcs.reduce](Erdos272/Graded/N339/GradeArcsBand.lean) leave `N ≤ 353` and `m ≤ 15`. [GradeGapsBand.reduce](Erdos272/Graded/N339/GradeGapsBand.lean) leaves just 17 pairs with `N ≥ 339`. For these, [consecutive hits on a residue class](Erdos272/Graded/N339/GradeLatticeGap.lean) restrict the available sites in a central interval.
* On 290–338, [GradeTernRun.reduce](Erdos272/Graded/N318/GradeThirdBand.lean) uses the defect of a member, its size minus the length of a longest progression in it. Two successive transversals bound the sum of these defects truncated at [three](Erdos272/Graded/N318/GradeThirdPayment.lean) or, through 317, [four](Erdos272/Graded/N310/GradeFourthPayment.lean). On 318–338 the remaining cuts are 12 and 13.
* On 290–317, [GradeQuadRun.reduce](Erdos272/Graded/N310/GradePeakBand.lean) leaves the 100 pairs with `N ≤ 309` and `10 ≤ m ≤ 14`. [GradeSquareRun.reduce](Erdos272/Graded/N294/GradeSquareBand.lean) leaves only the 16 pairs with `N ≤ 293` and `10 ≤ m ≤ 13`. [GradeZoneRun.middle](Erdos272/Graded/N290/GradeZoneBand.lean) excludes all 16.

### Why interval completion helps twice

Take the step-one members of length at least two. They are pairwise intersecting intervals, so they have a common point `a`, possibly different from `c`. If their number is large enough, [GradeSquare.spread](Erdos272/Graded/N294/GradeSquareSpan.lean) finds two intervals containing `[a−t,a+t]` whose union misses at most `r` points. The [consecutive-pair bound](Erdos272/Graded/N294/GradeSquarePair.lean) and the [missing intervals](Erdos272/Graded/N294/GradeSquareHoles.lean) control how many intervals inside that segment are already present.

Adjoin the missing nonsingleton subintervals through `a` to the **interval family alone**. Each lies in an old interval. Consequently the [triple shadow](Erdos272/Graded/N294/GradeSquareFill.lean) stays the same, and so does the [union of intervals through each point](Erdos272/Graded/N290/GradeZoneFill.lean). An added interval could miss a crooked member. The [exterior-point count](Erdos272/Graded/N290/GradeZoneLedger.lean) therefore keeps the original members and uses the auxiliary family only to estimate these unions. [GradeZone.scaled](Erdos272/Graded/N290/GradeZoneRows.lean) keeps the original coefficients for the single-point terms.

For the [terminal case at cut 12](Erdos272/Graded/N290/GradeZoneEnd12.lean) with `N = 291`, the coefficient falls from 151 to 79. At weight 368 the deduction for 444 intervals rises from 96,348 to 128,316. The [rounding allowance](Erdos272/Graded/N290/GradeZoneCredit.lean) rises from 4 to 5. [N290.lean](tests/N290.lean) checks these numbers, the prefix counts, the last cut reduction and the public theorem at the endpoints.

## The window from 699 to 703

[Global699.lean](Erdos272/Global/N699/Global699.lean) handles the five integers from 699 to 703. It uses [Global704.lean](Erdos272/Global/N704/Global704.lean) for all larger grounds.

**Completing an interval class.** For a fixed step, rescale the progressions to intervals on a grid of width at most `w`. They have a common point `c`. Suppose their lengths exceed `k`. If one interval contains `[c−k,c+k]`, add every interval through `c` of length 2 through `k` for the purpose of estimating the class. Each length `j` gives `j` new intervals. Every triple they cover already lies in the original interval, so their addition leaves the triple shadow unchanged.

If there is no such interval, each covered pair of endpoints straddling `c` has at least one endpoint at distance less than `k` from it. Counting these pairs and the intervals with one endpoint at `c` gives a bound of `kw` on the size of the class. See [CenterFill.lean](Erdos272/Geometry/N699/CenterFill.lean), [CenterFrame.lean](Erdos272/Geometry/N699/CenterFrame.lean) and [CenterCubic.lean](Erdos272/Arithmetic/N699/CenterCubic.lean).

**Counting earlier hits.** [CenterBands.lean](Erdos272/Certificates/N699/CenterBands.lean) keeps the full degree bound. Charging a member to its first hit on a transversal of size `u` allows at most `N−i−2` members at position `i`, starting at zero. Summing gives `uN−u(u+3)/2`.

At `N=699, m=17, t=14, v=15` with the smallest member containing the root, the interval estimate saves `90 × (540+349+232+139+99) = 122310`. The degree correction saves `170 × 709 = 120530`. Together they turn a deficit of 238359 into a margin of 4481.

## The window from 704 to 706

[Global704.lean](Erdos272/Global/N704/Global704.lean) treats 704, 705 and 706 and invokes [Global707.lean](Erdos272/Global/N707/Global707.lean) for larger grounds.

**A shorter transversal.** Let a member `V` miss a point `c` and have size at most `v−1`. In the crossing case, for every point of `V` there is a member through `c` of size at most `v` missing that point. After removing `c`, each such member still meets `V`. [OutsideHit.lean](Erdos272/Counting/N704/OutsideHit.lean) uses `V` to bound the members through `c`, then uses the proper overlap for the members missing `c`. The combined multiplier is at most `(v−1)²+1`. At `N=706, m=18, t=16, v=17` this lowers the charge from 199171 to 197633 when the smallest member misses `c`.

**Triples through a point.** Suppose more than `N` members of size at most `b` miss `c` and are not arithmetic progressions. At most one point belongs to all these members, by the two-point capacity bound. Fix one such member `T`. Each triple through `c` meets `T` at some `x`. Apart from the possible common point, choose another such member missing `x`. It must contain the last point of the triple. [OutsideTriples.lean](Erdos272/Counting/N704/OutsideTriples.lean) therefore gives at most `N+b²` triples through `c`.

[OutsideAvoiders.lean](Erdos272/Retention/N704/OutsideAvoiders.lean) uses this estimate with `b=s+2`, where `s` is the minimum size among the omitted members. If too few members have size at most `s+2` and more than `8N` are omitted, at least `7N` members each supply an extra 112 intrinsic triples. Both cases yield the required bound of `8N` on the number omitted.

**Finite sum.** [OutsideTailBound.lean](Erdos272/Counting/N704/OutsideTailBound.lean) evaluates the terms from 2 to 8 exactly and uses an integral estimate up to the actual ground size. This bounds the sum of inverse squares from 2 through `N` by 0.6437 for `8 ≤ N ≤ 706`.

## The window from 707 to 709

[Global707.lean](Erdos272/Global/N707/Global707.lean) proves the bound on these three grounds and applies [Global710.lean](Erdos272/Global/N710/Global710.lean) for every larger one.

**Two successive first intersections.** Order a transversal of size `p` and assign each member to the first point `x` it meets. Suppose the members assigned to `x` also meet a second transversal of at most `u` points that omits `x`. They already avoid the set `X` of points preceding `x`. Remove `X` from the second transversal before assigning the second intersection. The two sets of excluded points are now disjoint.

Write `e(S)` for the size of a member minus the length of its longest arithmetic progression. For `N ≤ 720`, [PrefixMass.lean](Erdos272/Counting/N707/PrefixMass.lean) bounds the sum of `min(5, e(S))` in the group of `x` by `u(N+41−|X|)+318`. Adding over the first transversal gives

    p·(u·(N+41)+318) − u·p(p−1)/2.

[PrefixCost.lean](Erdos272/Counting/N707/PrefixCost.lean) derives the corresponding bounds when the transversals overlap or a common point must first be removed. [PrefixBands.lean](Erdos272/Certificates/N707/PrefixBands.lean) uses this deduction in the three cases `(16,17)`, `(17,17)` and `(18,18)`.

**A common point in the retained family.** Each member containing the common point that is not an arithmetic progression accounts for at least one intrinsic triple. [PrefixAvoiders.lean](Erdos272/Retention/N707/PrefixAvoiders.lean) uses this extra term to lower the coefficient on these members from 520 to 519. [PrefixEnd.lean](Erdos272/Retention/N707/PrefixEnd.lean) needs only 340 positions to the right of the common point.

Once every omitted member has size above `0.57N`, every two meet in a progression of size at least `0.14N`. Set `k = ⌈0.543N⌉`. [PrefixKernel.lean](Erdos272/Counting/N707/PrefixKernel.lean) shows that each omitted member with longest progression shorter than `k` accounts for at least `N²` private triples. There are at most `N/6` of these members. The others share a central interval and number at most `2N−2k`. Their combined bound of `1.09N` suffices for [PrefixAxes.lean](Erdos272/Retention/N707/PrefixAxes.lean) to reach density `0.579`.

## The window from 710 to 711

[Global710.lean](Erdos272/Global/N710/Global710.lean) handles 710 and 711 together. From 712 onward it applies [Global712.lean](Erdos272/Global/N712/Global712.lean).

**Counting exterior points.** For a member `S`, let `e(S)` be its size minus the length of a longest arithmetic progression in it. Suppose each member of a subfamily contains `x` and meets a set of `p` other points. For `N ≤ 720`, [ShortTariff.lean](Erdos272/Counting/N710/ShortTariff.lean) bounds the sum of `min(5, e(S))` by `p(N+41)+318`.

For two fixed points at distance `g`, the lengths outside them sum to at most `719−g`. Let `q` divide `g` and put `h = g/q`. At step `2h`, when `q/2` is prime, every index coprime to `q/2` identifies an exterior site by its gcd with the gap. The remaining indices are multiples of that prime. Given reached prefix lengths `a` and `b`, their count is at most `⌊a/(q/2)⌋ + ⌊b/(q/2)⌋ ≤ ⌊(a+b)/(q/2)⌋`. [ShortRates.lean](Erdos272/Counting/N710/ShortRates.lean) proves the prefix estimate.

[ShortPeaks.lean](Erdos272/Counting/N710/ShortPeaks.lean) uses the earlier bound away from five specified gaps. The positive excesses above 59 at gaps 60, 120, 168, 180 and 240 are bounded by 25, 36, 1, 15 and 14 respectively. They sum to 91. Each gap occurs at most twice from `x`. Assigning a member to the first of the `p` points it meets excludes the preceding points and saves `p(p−1)/2` in total. Since `16p − p(p−1)/2 ≤ 136`, the constant becomes `136 + 2·91 = 318`.

**Recovering the family at a common point.** The [linear bound on triples](Erdos272/Retention/N710/ShortAvoiders.lean) is `56s−2666` for members of size `s ≥ 61` that are not arithmetic progressions. At weight 520 it bounds the number of omitted members by `8N`. The [endpoint estimate](Erdos272/Retention/N710/ShortAxes.lean) then gives `N−c ≥ 350` even for `N = 710`. Twelve steps increase the lower bound for the size of each member avoiding `c` from `0.085N` to `0.579N`.

## The window from 712 to 723

[Global712.lean](Erdos272/Global/N712/Global712.lean) handles `712 ≤ N ≤ 723` and invokes the [proof from 724 onward](Erdos272/Global/N724/Global724.lean) for larger grounds. The proof separates two cases according to whether the retained members that are not progressions share a point.

**Counting triples at the first empty intersection.** Fix a longest progression `P` in a member `S`. A triple that lies in no progression contained in `S` cannot belong to a second member. Otherwise the intersection would be such a progression. When an exterior point lies on the same lattice as `P`, the missing site just beyond the endpoint rules out many triples. [Missing site](Erdos272/Core/N712/GapCoreNear.lean) · [Pair count](Erdos272/Core/N712/GapCoreCount.lean)

For example, suppose `P` has length 13 and `S` has four exterior points. The target is 50 triples per exterior point, each with two points of `P`. Only at distance six steps from an endpoint can the estimate drop to 49. In that case a point four steps from the same endpoint is present and accounts for at least 53. This gives at least `53 + 3 × 49 = 200` triples even if all three other estimates fall short. The six pairs of exterior points add at least 12 more, raising the previous bound from 184 to 212. [Compensation](Erdos272/Core/N712/GapCoreRate.lean) · [Combined bound](Erdos272/Core/N712/GapCoreFloor.lean) · [Cut at 17](Erdos272/Arithmetic/N712/EdgeGapCore.lean)

**Recovering the family at a common point.** Keeping the full correction `60 − (5/2)(L − c)` in the endpoint inequality gives `N − c ≥ 350`. Counting long progressions that avoid the common point together with omitted members allows an earlier reduction in the maximum step. Twelve successive estimates show that each member avoiding the common point has size greater than `0.579N`. [Endpoint inequality](Erdos272/Retention/N712/GapCoreProfile.lean) · [Step sums](Erdos272/Counting/N712/GapCoreMoment.lean) · [Density estimates](Erdos272/Retention/N712/GapCoreAxes.lean) · [Recovery](Erdos272/Retention/N712/GapCoreCommon.lean)

## The window from 724 to 735

[Global724.lean](Erdos272/Global/N724/Global724.lean) handles `724 ≤ N ≤ 735` and invokes the [proof from 736 onward](Erdos272/Global/N736/Global736.lean) for larger grounds.

For members containing two fixed points at distance `g`, the total space beyond the two endpoints is at most `734 − g`. Parity of a greatest common divisor distinguishes the exterior sites charged to steps of two or three times a divisor of `g`. Only six distances need a surcharge. Assigning each member to the first point it meets in a transversal of size at most `u` gives the bound `u(N + 41) + 374` for the sum of defects truncated at five. [Distinct sites](Erdos272/Counting/N724/FlankDisjoint.lean) · [Six distances](Erdos272/Counting/N724/FlankUniform.lean) · [Transversal estimate](Erdos272/Counting/N724/FlankTariff.lean)

In the common-point case, the proof keeps both endpoint lengths in the estimate for short progressions. It also bounds the intersection of all members that avoid the common point by the size of the smallest such member. Combining these two savings yields a lower bound of `0.578N` for the size of each such member. [Short progressions](Erdos272/Counting/N724/FlankObstruction.lean) · [Quadratic estimate](Erdos272/Arithmetic/N724/FlankSquare.lean) · [Recovery](Erdos272/Retention/N724/FlankCommon.lean)

## The window from 736 to 749

This proof covers `736 ≤ N ≤ 749` and invokes the [previous result](Erdos272/Global/N750/Global750.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N736/Global736.lean)

Let `P` be a longest arithmetic progression in a member `S` and write `e` for the number of points of `S` outside `P`. When `12 ≤ |P| ≤ 15`, each pair of exterior points forms at least two triples with points of `P` that no progression in `S` contains. This adds `e(e−1)` triples to the count with one exterior point. The proof uses prime factors of the distance between the exterior points and a bound on the length of a progression through both of them. [Divisibility](Erdos272/Core/N736/TwoMarksFactors.lean) · [Length estimate](Erdos272/Core/N736/TwoMarksGeometry.lean) · [Triple count](Erdos272/Core/N736/TwoMarksSource.lean)

For members sharing a point, the proof keeps the dependence on the lengths to its left and right in the harmonic sum. It also treats short gaps on the two sides separately before raising the minimum size of a member that avoids the point. [Harmonic estimate](Erdos272/Retention/N736/TwoMarksPrepare.lean) · [Divisor estimate](Erdos272/Arithmetic/N736/TwoMarksDivisor.lean) · [Density bounds](Erdos272/Retention/N736/TwoMarksAxes.lean) · [Recovery](Erdos272/Retention/N736/TwoMarksCommon.lean)

## The window from 750 to 763

This proof covers `750 ≤ N ≤ 763` and invokes the [previous result](Erdos272/Global/N764/Global764.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N750/Global750.lean)

Consider a progression of step `d` and an interval of width at least `(k+2)d`. If the progression has points on both sides, it contains at least `k+2` points inside the interval. A marked point limits that intersection to `k+1`, so the exterior points all lie on one side. A quadratic estimate covers the narrower intervals. [One-sided bound](Erdos272/Counting/N750/SpanZone.lean) · [Area estimate](Erdos272/Counting/N750/SpanArea.lean)

For a common root, the proof bounds the numbers of progressions avoiding it in steps `7–11` and `5–6` using their minimum lengths. As the minimum size increases, the extra cost for steps `7–11` drops from `2028` to `106`. A sharper divisor estimate rules out a gap below `110`. [Progression counts](Erdos272/Counting/N750/SpanMoment.lean) · [Divisor estimate](Erdos272/Arithmetic/N750/SpanDivisor.lean) · [Density bounds](Erdos272/Retention/N750/SpanAxes.lean) · [Recovery](Erdos272/Retention/N750/SpanCommon.lean)

## The window from 764 to 774

This proof covers `764 ≤ N ≤ 774` and invokes the [previous result](Erdos272/Global/N775/Global775.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N764/Global764.lean)

When the intervals all contain `c`, their sets of left and right endpoints can overlap only at `c`. Remove the smaller of the two groups of intervals that have `c` as an endpoint. This costs at most `⌊(n+1)/2⌋` intervals. If a member has an arithmetic core of length `t` and at least one additional point, the uniform triple bound also applies at `t+1`. [Endpoint estimate](Erdos272/Counting/N764/BalanceArea.lean) · [Triple bound](Erdos272/Certificates/N764/BalanceFloor.lean)

When there is a common root, write the width as `L+b`, where `b=N−R`. The boundary error is affine in this width. If the two counting inequalities have weights `w` and `f`, the total contribution of the error is `(w+f)(α(L+b)+β)`. Keeping both variables until the final square is completed gives stronger bounds for all the intermediate densities. [Quadratic estimate](Erdos272/Arithmetic/N764/BalanceSquare.lean) · [Density steps](Erdos272/Retention/N764/BalanceAxes.lean) · [Recovery](Erdos272/Retention/N764/BalanceCommon.lean)

## The window from 775 to 799

This proof covers `775 ≤ N ≤ 799` and invokes the [previous result](Erdos272/Global/N800/Global800.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N775/Global775.lean)

At a fixed step `d`, an exceptional member consists of a maximum progression and one extra point. A midpoint argument places the extra point on the same residue class whenever the member has too few private triples. Pairwise intersection then puts the entire class on one lattice line. Group members by their extra point. At most one group has more than four members. To see this, remove progressions containing the other group's extra point, then use the earliest right endpoint in the two remaining groups. [Line bound](Erdos272/Counting/N775/OffsetLine.lean) · [Total count](Erdos272/Counting/N775/OffsetTotal.lean)

The number of available sites decreases with the step size. The proof assigns weights in descending order, capping each prefix of `d` steps at `r d`. It combines the two sums before rounding. [Weights](Erdos272/Counting/N775/OffsetMarks.lean) · [Interval estimates](Erdos272/Certificates/N775/OffsetBands.lean)

For a common root, set `x=c−1`. Each step up to 60 is either active or inactive. The inactive estimate reserves `(2(N−1)−8x/5)/d`, which covers `(8x−12x²/774)/d` by completing a square. For active steps the same amount can be taken out of the linear height cost. Counting it only once strengthens all the density bounds at the same time. [Shared cost](Erdos272/Counting/N775/OffsetBudget.lean) · [Inactive steps](Erdos272/Retention/N775/OffsetTail.lean) · [Recovery](Erdos272/Retention/N775/OffsetCommon.lean)

## The window from 800 to 849

This proof covers `800 ≤ N ≤ 849` and invokes the [previous result](Erdos272/Global/N850/Global850.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N800/Global800.lean)

Consider a member whose trace from the root `c` to a point at or beyond `L` is a progression. In the case with no private witness at or beyond `L`, a private pair has the form `{c+d,z}` with `z<c` and `c−z` a proper multiple of `d`. Write `d=2^i h` with `h` odd. The pair `((c−z)/h,h)` identifies the member. Indeed, if two members shared a label, the smaller step would fill the other member's private pair. Splitting the count at quotient 31 gives at most `3.20c+15` labels for `c≤680`. [Trace argument](Erdos272/Counting/N800/TransferLeft.lean) · [Count](Erdos272/Arithmetic/N800/TransferHyperbola.lean) · [Recovery](Erdos272/Retention/N800/TransferCommon.lean)

For a fixed family, the number of available sites decreases weakly with the step size. Move the weights on steps `1,…,h` to `h+1,…,2h`. A partial sum through any step still costs at most the original sum. This gives a sharper interpolation between two estimates for each step, including at the first obstruction sizes 20 and 21. [Weight transfer](Erdos272/Counting/N800/TransferMarks.lean) · [Interval bounds](Erdos272/Certificates/N800/TransferBands.lean)

## The window from 850 to 899

This proof covers `850 ≤ N ≤ 899` and invokes the [previous result](Erdos272/Global/N900/Global900.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N850/Global850.lean)

Fix two points `x < y`. Missing steps between them that have the same odd part form a divisibility chain. Two different members cannot witness missing steps on this chain, because their intersection would fill the coarser progression. Outside the two points, charge a site reached with step `2h` to that site when its index is coprime to `(y−x)/(2h)`. Its distance from the endpoint determines `2h` by a gcd, so this charge is unique. For the second hit with `K = 18`, the resulting additive term falls from 134 to 78. [Chains](Erdos272/Counting/N850/ChainFault.lean) · [Exterior sites](Erdos272/Counting/N850/ChainOutside.lean) · [Counting](Erdos272/Counting/N850/ChainMass.lean) · [Second hit](Erdos272/Certificates/N850/ChainTariff.lean)

In the common point argument, take a retained root `c` and a family member contained in `[L,N]` with `c < L`. Any member that is a progression starting at `c` with step `d` and `k+1` terms must satisfy `dk ≥ L−c`. Removing the forbidden lengths and accounting for missing multiples of 2 and 3 sharpens the density estimates. Under the near-extremal and orientation hypotheses, every progression in the family avoiding `c` is then an interval of more than `0.574N` elements. [Endpoints](Erdos272/Retention/N850/ChainEnd.lean) · [Size estimates](Erdos272/Retention/N850/ChainAxes.lean) · [Recovery](Erdos272/Retention/N850/ChainCommon.lean)

## The window from 900 to 949

This proof covers `900 ≤ N ≤ 949` and invokes the [previous result](Erdos272/Global/N950/Global950.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N900/Global900.lean)

Fix two points shared by several sets. Where a progression through the points stops extending at a finer step, count only the available sites on that side. Summing both sides uses the entire exterior length once. This gives a smaller charge for the points outside a maximum progression. [Sites](Erdos272/Counting/N900/ReachSites.lean) · [Counting](Erdos272/Counting/N900/ReachMass.lean) · [Uniform bound](Erdos272/Arithmetic/N900/ReachUniform.lean) · [Cut bounds](Erdos272/Certificates/N900/ReachBands.lean)

For a common point `c`, count pairs of divisors for which neither divides the other. For `d = 2` and `d = 3`, suppose some progression through `c` has step divisible by `d`. Every member of step `d` must then lie in the residue class of `c` modulo `d`. If no such rooted progression exists, remove all multiples of `d` from the exterior count of rooted progressions. The resulting size bounds force each progression missing `c` to be an interval of more than `0.572N` elements. [Divisor pairs](Erdos272/Counting/N900/ReachMoment.lean) · [Residues](Erdos272/Retention/N900/ReachHead.lean) · [Exterior](Erdos272/Retention/N900/ReachExterior.lean) · [Size bounds](Erdos272/Retention/N900/ReachAxes.lean) · [Recovery](Erdos272/Retention/N900/ReachCommon.lean)

## The window from 950 to 999

This proof covers `950 ≤ N ≤ 999` and invokes the [previous result](Erdos272/Global/N1000/Global1000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N950/Global950.lean)

Two progressions of the same step that meet outside an interval have nested intersections with it. Hence the overlap outside the interval and the sites lost inside it can be bounded jointly. The area estimate for the unit-step intervals also counts a guaranteed contribution at every unused endpoint site. These bounds give an improved charge for points outside a maximum progression. [Overlap](Erdos272/Counting/N950/MarginJoint.lean) · [Area](Erdos272/Counting/N950/MarginArea.lean) · [Summation](Erdos272/Counting/N950/MarginCredit.lean) · [Combination](Erdos272/Certificates/N950/MarginBands.lean)

In the common-root case a first estimate bounds the step of every progression missing the root by 11. Raising its size bound to more than `0.126N` excludes steps 8 through 11. After a sequence of size improvements, each such progression is an interval with more than `0.572N` points. One of them fits inside `[c+1,R]`, so `c+N−R ≤ 0.428N`. Adding multiples of this inequality to the quadratic estimate gives all four bounds for recovery. [Seven steps](Erdos272/Retention/N950/MarginSeven.lean) · [Size bounds](Erdos272/Retention/N950/MarginAxes.lean) · [Final inequalities](Erdos272/Retention/N950/MarginSupply.lean) · [Recovery](Erdos272/Retention/N950/MarginCommon.lean)

## The window from 1000 to 1049

This proof covers `1000 ≤ N ≤ 1049` and invokes the [previous result](Erdos272/Global/N1050/Global1050.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1000/Global1000.lean)

For a point `x` let `Z(x)` be the union of the unit-step progressions through `x`, together with `x` itself. At a point between two others, all intervals through at least one of them still meet the middle point. Otherwise two of the intervals would be disjoint. Thus the points with `|Z(x)|` above any fixed threshold form an interval. For a member with a long progression of step `d` and few other points, this interval can exclude those other points. Counting the remaining sites in the two end segments improves the bound at each step. [Interval lemma](Erdos272/Counting/N1000/VisibleZone.lean) · [Endpoint count](Erdos272/Counting/N1000/VisiblePivot.lean) · [Summation](Erdos272/Counting/N1000/VisibleCredit.lean) · [Combination](Erdos272/Certificates/N1000/VisibleBands.lean)

When the retained crooked members have a common root `c`, the middle sum uses the first 18 spacings and the bound `d⌊a/d⌋ ≥ a−d+1`. The density argument shows that every member missing `c` has more than `0.606N` points in the remaining case. For the last count the left endpoint is strictly below `c`. If `L=c+1`, every progression through those two points has step one. Otherwise `c+2 ≤ L` gives a stronger quadratic bound. [Middle sum](Erdos272/Counting/N1000/VisibleMiddle.lean) · [Density](Erdos272/Retention/N1000/VisibleAxes.lean) · [Adjacent endpoints](Erdos272/Retention/N1000/VisibleBoundary.lean) · [Final inequalities](Erdos272/Retention/N1000/VisibleSupply.lean)

## The window from 1050 to 1094

This proof covers `1050 ≤ N ≤ 1094` and invokes the [previous result](Erdos272/Global/N1095/Global1095.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1050/Global1050.lean)

For the first empty kernel at size `m`, consider the first size below `m` at which there are more than `N` crooked members of that size or smaller. They all contain the root. Two of them meet again off the root, which reduces the number of choices for a covering pair. If no such size exists, an intersection of size between `2` and `m-2` in the last layer gives a similar improvement. In the remaining case the last layer has at most `mN` members, so the estimate can start at `m+1`. [Layer dichotomy](Erdos272/Counting/N1050/CrowdedThreshold.lean) · [Combination](Erdos272/Certificates/N1050/CrowdedBands.lean) · [Case m = 20](Erdos272/Arithmetic/N1050/MiddleCrowded.lean)

When the retained crooked members have a common root, the proof counts multiples in each short interval using both endpoints. The resulting bounds for coprime pairs reduce the middle sum. In the final density estimate, every member missing the root has more than `0.607N` points. [Sieve](Erdos272/Counting/N1050/CrowdedSieve.lean) · [Triangle bound](Erdos272/Counting/N1050/CrowdedTriangle.lean) · [Summation](Erdos272/Arithmetic/N1050/CrowdedMoment.lean) · [Density](Erdos272/Retention/N1050/CrowdedAxes.lean)

## The window from 1095 to 1119

This proof covers `1095 ≤ N ≤ 1119` and invokes the [previous result](Erdos272/Global/N1120/Global1120.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1095/Global1095.lean)

Let `V` be a smallest member with at least two points. When the root belongs to `V`, deleting it reduces the transversal available to members missing the root. Otherwise `V` itself bounds the number of members through the root. Use the lower endpoint of the size interval of `V` to bound how much the short members can cost. These estimates cover `19 ≤ m ≤ 22`. [Counting](Erdos272/Certificates/N1095/CrossPrice.lean) · [Cut proof](Erdos272/Certificates/N1095/CrossBands.lean) · [Case m = 21](Erdos272/Arithmetic/N1095/CoreCross.lean)

For a common root, symmetry of the coprime rectangle reduces the middle count to a triangle. After completing the square, the remaining error is strictly less than one. Integrality gives a second bound on the contribution of each step. Summing the better bound at each step shows that every member missing the root has more than `0.606N` points. [Triangle bound](Erdos272/Counting/N1095/CrossTriangle.lean) · [Summation](Erdos272/Arithmetic/N1095/CrossMoment.lean) · [Density](Erdos272/Retention/N1095/CrossAxes.lean)

## The window from 1120 to 1159

This proof covers `1120 ≤ N ≤ 1159` and invokes the [previous result](Erdos272/Global/N1160/Global1160.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1120/Global1120.lean)

At the first empty-kernel cut, keep track of the smallest member and the cutoff at which the short members cease to have a second common point. The two parameters bound the number of members and the remaining cost of short sets at the same time. This gives a sharper estimate for `18 ≤ m ≤ 25`. [Counting](Erdos272/Certificates/N1120/JointPrice.lean) · [Cut proof](Erdos272/Certificates/N1120/JointBands.lean) · [Case m = 21](Erdos272/Arithmetic/N1120/CoreJoint.lean)

For a common root, halving both endpoints converts the sum over even step sizes into a divisor sum. Separating the case `L−c = 1` also improves the middle count. These bounds imply that each member missing the root has more than `0.605N` points. [Even steps](Erdos272/Retention/N1120/JointEven.lean) · [Middle count](Erdos272/Counting/N1120/JointMiddle.lean) · [Density](Erdos272/Retention/N1120/JointAxes.lean)

## The window from 1160 to 1199

This proof covers `1160 ≤ N ≤ 1199` and invokes the [previous result](Erdos272/Global/N1200/Global1200.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1160/Global1160.lean)

For a common root, retaining the mixed term for step three pays for a boundary loss of `c(L−c)/12`. The resulting inequalities imply that each member missing the root has more than `0.603N` points. Four projections of one quadratic inequality give the bounds needed for recovery. [Summation](Erdos272/Counting/N1160/TwinMiddle.lean) · [Density](Erdos272/Retention/N1160/TwinAxes.lean) · [Projections](Erdos272/Retention/N1160/TwinSupply.lean)

At the first empty-kernel cut, fix a step and a point outside the longest progression in each set. Trimming the left ends of the progressions makes them disjoint. Count them separately in each residue class to keep the integer rounding. When a set has just one exterior point, two disjoint blocks of progressions force that point to lie in the block its progression misses. [Packing](Erdos272/Counting/N1160/TwinLine.lean) · [Disjoint blocks](Erdos272/Counting/N1160/TwinBlocks.lean) · [Central cuts](Erdos272/Arithmetic/N1160/CoreTwin.lean)

## The window from 1200 to 1263

This proof covers `1200 ≤ N ≤ 1263` and invokes the [previous result](Erdos272/Global/N1264/Global1264.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1200/Global1200.lean)

For a common root, sum the coprime counts for the first twelve steps before bounding the remaining steps. Completing each translated triangle gives a gain of `3L(L−c)/20` with a linear error of `3L−c+24`. The same estimate bounds the loss when a stepped set of lattice points is completed to a rectangle. [Triangle bound](Erdos272/Counting/N1200/DescentTriangle.lean) · [Summation](Erdos272/Counting/N1200/DescentMiddle.lean) · [Common root](Erdos272/Retention/N1200/DescentCommon.lean)

At an empty-kernel cut, fix two anchors a distance `g` apart. For each even denominator `q` a change of step by a factor of two uses an exterior point at distance `2g/q` from one end. These points are distinct across denominators and lie outside the segment charged to the totients. In a short residue class all long progressions have a common point. Removing a largest such class gives a tighter bound for the remaining sets. [Exterior points](Erdos272/Counting/N1200/DescentExterior.lean) · [Residue classes](Erdos272/Counting/N1200/DescentPivot.lean) · [Central cuts](Erdos272/Arithmetic/N1200/CoreDescent.lean)

## The window from 1264 to 1309

This proof covers `1264 ≤ N ≤ 1309` and invokes the [previous result](Erdos272/Global/N1310/Global1310.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1264/Global1264.lean)

In the common-root case, reflecting coprime pairs across the diagonal turns a rectangle count into the difference of triangular counts. The translated triangle admits an upper bound from inclusion-exclusion at the primes 2, 3, 5, 7 and 11. The remaining triangles sum exactly when grouped by the greatest common divisor. This gives a linear error of `9c/5` in the central range. [Rectangle identity](Erdos272/Counting/N1264/SymmetricRectangle.lean) · [Divisor sum](Erdos272/Arithmetic/N1264/SymmetricMoment.lean) · [Resource bound](Erdos272/Counting/N1264/SymmetricMiddle.lean)

At the first empty-kernel cut, assign each set to the first point it meets in an ordered transversal. The sets assigned to point `i` omit the preceding `i−1` points. For a transversal of size `s` this saves `s(s−1)/2` in the support bound. Large displacements can also occur in only one direction from a fixed point. [Support count](Erdos272/Counting/N1264/SymmetricPair.lean) · [Transversal bound](Erdos272/Counting/N1264/SymmetricCover.lean) · [Central cuts](Erdos272/Arithmetic/N1264/CoreSymmetric.lean)

## The window from 1310 to 1359

This proof covers `1310 ≤ N ≤ 1359` and invokes the [previous result](Erdos272/Global/N1360/Global1360.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1310/Global1310.lean)

At the first cutoff `m`, all shorter non-progressions contain a point `c`. For `19 ≤ m ≤ 25` the proof chooses a second cutoff `v`. Before this cutoff, the short non-progressions share a second point and their number is at most `N`, unless the cutoff is already at its prescribed minimum. Removing `c` from the short transversals gives the coefficient `m + (v−1)²`. A secant line bounds the cost across the range of `v`. [Two-point bound](Erdos272/Counting/N1310/Dual1310Cross.lean) · [Interpolation](Erdos272/Certificates/N1310/Dual1310Flex.lean) · [Central cuts](Erdos272/Arithmetic/N1310/CoreDual1310.lean)

When the retained non-progressions share a root `c`, the proof counts possible right endpoints in `[R,N]` by the multiples of the step in `[R−c,N−c]`. A single divisor sum for steps above 11 serves all six stages. Every member missing `c` then has size greater than `3N/5`. [Divisor estimate](Erdos272/Arithmetic/N1310/Dual1310Divisor.lean) · [Endpoint count](Erdos272/Retention/N1310/Dual1310Exterior.lean) · [Density bounds](Erdos272/Retention/N1310/Dual1310Axes.lean)

## The window from 1360 to 1419

This proof covers `1360 ≤ N ≤ 1419` and invokes the [previous result](Erdos272/Global/N1420/Global1420.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1360/Global1360.lean)

For a selected step `d > 1` and upper endpoint `b` of a ground range, put `w = ⌊(b−1)/d⌋`. A cubic inequality bounds the cost of charging `w` to the triples covered by progressions of step `d`. The remaining positive part of `h−w` is paid only for progressions that meet the minimum length. At `m = 22` the proof uses `h = 1570` and splits the minimum size at 14 and 16. [Step estimate](Erdos272/Certificates/N1360/Width1360Price.lean) · [Central cuts](Erdos272/Arithmetic/N1360/CoreWidth1360.lean)

A non-progression of size `s ≥ 114` in this range contributes at least `29s²/100 − 3s` triples. For a common root of the retained non-progressions, at most `39N/5` non-progressions avoid that root in a family of size at least `B N`. A second projection supplies the 900 points needed to apply the exterior estimate. [Triple count](Erdos272/Counting/N1360/Width1360Pool.lean) · [Avoiders](Erdos272/Retention/N1360/Width1360Avoiders.lean) · [Projection](Erdos272/Retention/N1360/Width1360Axes.lean)

## The window from 1420 to 1459

This proof covers `1420 ≤ N ≤ 1459` and invokes the [previous result](Erdos272/Global/N1460/Global1460.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1420/Global1420.lean)

Let `c` be the common root and `L > c` the left endpoint of a member avoiding `c`. Boundary witnesses and progressions of step one with the specified endpoints share at most `N` distinct codes. The other progressions ending at `L` and containing `c` have steps dividing `L−c`. Their contribution is controlled by a reciprocal divisor sum with upper bounds `24/7` and `3/2 + (L−c)/12`. [Joint count](Erdos272/Retention/N1420/FusionBoundary.lean) · [Application](Erdos272/Retention/N1420/FusionPrepare.lean)

Two groups of marks can now start at different lengths. At `m = 20` these lengths are 20 and 18. A shortest nonsingleton of size at most 12 gives a small transversal. Sizes 13 through 15 give both a transversal and a restriction on progression lengths. For larger sizes the restriction gets stronger. [Bounds](Erdos272/Certificates/N1420/FusionBands.lean) · [Cut at 20](Erdos272/Arithmetic/N1420/MidFusion.lean)

## The window from 1460 to 1499

This proof covers `1460 ≤ N ≤ 1499` and invokes the [previous result](Erdos272/Global/N1500/Global1500.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1460/Global1460.lean)

For progressions through `c`, put `n = N−1`, `A = c−1` and `B = N−c`. A step `d` allows at most `AB/d² + n/d` endpoint pairs after removing the origin. If the step is inactive, one side of the rectangle has length at most one. Excluding active steps up to 60, the sum is at most `n²/242 + 10.77n − 7.49A + 60` under `100c < 54N`. The identity `D₁(a) = EndpointCount(a) + a + ⌊a/2⌋` also bounds the two divisor sums on opposite sides of the root. [Rectangles](Erdos272/Retention/N1460/RectangleTail.lean) · [Divisor sums](Erdos272/Retention/N1460/RectanglePrepare.lean)

The cubic `x²(t−x)` exceeds or equals its chord on the required interval because their difference factors as `(x−l)(b−x)(x+l+b−t)`. This gives a uniform estimate for the short cores. The first cut with an empty kernel uses 20 ranges of `m` from 12 through 113 and a separate bound for larger cuts. [Cubic bound](Erdos272/Counting/N1460/RectangleKernel.lean) · [Cuts](Erdos272/Global/N1460/Global1460.lean)

## The window from 1500 to 1599

This proof covers `1500 ≤ N ≤ 1599` and invokes the [previous result](Erdos272/Global/N1600/Global1600.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1500/Global1500.lean)

A short nonsingleton member meets every other member, even when the short member is itself an arithmetic progression. If every nonsingleton is longer than the chosen cutoff, fewer progressions can occur outside the step list. The two cases use the same parameters in each of 18 ranges of `m`. [Cut estimate](Erdos272/Certificates/N1500/MinimumUpper.lean) · [Bands](Erdos272/Certificates/N1500/MinimumBands.lean)

With a common root, the first density bound forces each retained member to have size greater than `0.574N`. Counting triples that produce short cores then bounds the number of omitted members by `N`. A second pass raises the density to `0.596N` and lowers the omission bound to `187N/200`. A weighted divisor sum controls progressions crossing both endpoints in the final width estimate. [Density](Erdos272/Retention/N1500/MinimumDensity.lean) · [Divisor sum](Erdos272/Arithmetic/N1500/MinimumDivisor.lean) · [Width](Erdos272/Retention/N1500/MinimumSupply.lean)

## The window from 1600 to 1699

This proof covers `1600 ≤ N ≤ 1699` and invokes the [previous result](Erdos272/Global/N1700/Global1700.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1600/Global1600.lean)

For a fixed first anchor, a second anchor at distance `g` has at most two possible positions. Only five distances can raise the pair estimate above its baseline. Charging their excess once per first anchor lowers the fifth-order coefficient to 278 at `m = 24`. [Divisor weights](Erdos272/Arithmetic/N1600/SpikeWeight.lean) · [Traces](Erdos272/Counting/N1600/SpikePair.lean) · [Sum over anchors](Erdos272/Counting/N1600/SpikeMass.lean)

When the retained family has a common root, a progression of length at least four has step at most `⌊(N−1)/3⌋`. Deducting the tail of the sum of squares and bounding reciprocal divisor sums at the endpoint give the width needed for restoration. [Tail estimate](Erdos272/Retention/N1600/SpikeTail.lean) · [Divisor sum](Erdos272/Arithmetic/N1600/SpikeSigma.lean) · [Width](Erdos272/Retention/N1600/SpikeSupply.lean)

## The window from 1700 to 1799

This proof covers `1700 ≤ N ≤ 1799` and invokes the [previous result](Erdos272/Global/N1800/Global1800.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1700/Global1700.lean)

Fix a step and choose a large subfamily whose cores share a point and whose union ends as early as possible. Remove the members whose cores contain that last point. Every remaining member meets the union, but a point of the union lies in few remaining cores. This lowers the charge for either a core endpoint or an exterior point of each member. [Choice of endpoint](Erdos272/Counting/N1700/FocalPivot.lean) · [Ordered pairs](Erdos272/Counting/N1700/FocalSparse.lean) · [Sum over steps](Erdos272/Counting/N1700/FocalMarks.lean)

If all retained sets contain the root and the common kernel has at most one point, the first 26 steps suffice for the counting estimate. In the other case, the density argument raises the size of every set avoiding the root above `0.594 N`. When `L < R`, progressions counted at the upper endpoint `L` contain the root `c`, so their step divides `L-c`. [Step budget](Erdos272/Retention/N1700/FocalBudget.lean) · [Density](Erdos272/Retention/N1700/FocalAxes.lean) · [Endpoint estimate](Erdos272/Retention/N1700/FocalHigh.lean)

## The window from 1800 to 1899

This proof covers `1800 ≤ N ≤ 1899` and invokes the [previous result](Erdos272/Global/N1900/Global1900.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1800/Global1800.lean)

For a fixed step, when a residue class has at most `2a` points, its cores of length at least `a+1` share a point. If the class has more members than the maximum member size, removing the sets whose cores contain that point forces every remaining set to use an exterior point in the class. Count the remaining ordered pairs in both directions, charging an intersection of two cores only once. [Pivot](Erdos272/Counting/N1800/CosetPivot.lean) · [Sum over steps](Erdos272/Counting/N1800/CosetMarks.lean)

In the common-root case, the step bound drops from eleven to five, then to three, two and one. The final projection retains a contribution from the shorter harmonic sum at the root. [Density and projections](Erdos272/Retention/N1800/CosetAxes.lean) · [Endpoint estimate](Erdos272/Retention/N1800/CosetPrepare.lean)

## The window from 1900 to 1999

This proof covers `1900 ≤ N ≤ 1999` and invokes the [previous result](Erdos272/Global/N2000/Global2000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N1900/Global1900.lean)

For an even row `i` the terms at `d` and `2d` have opposite coefficients whenever `d` is odd. The difference of the two floors counts odd multiples of `d`. Its absolute error is at most one half and the term at `d=1` has no loss. All remaining even terms have zero coefficient. Summing the resulting errors gives bounds of `4c` up to 1120 and `3.5c` up to 700. [Divisor pairing](Erdos272/Counting/N1900/PairedRow.lean) · [Monotone sums](Erdos272/Arithmetic/N1900/PairedError.lean)

For progressions avoiding the root, the first estimate at step two bounds the number of omitted members. The second estimate uses that bound to force their sizes above half the ground. The cut argument uses one cubic inequality with a variable interval price. [Density](Erdos272/Retention/N1900/PairedAxes.lean) · [Variable price](Erdos272/Certificates/N1900/PairedUpper.lean)

## The window from 2000 to 2099

This proof covers `2000 ≤ N ≤ 2099` and invokes the [previous result](Erdos272/Global/N2100/Global2100.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N2000/Global2000.lean)

An interval through a marked point cuts the member in an arithmetic progression. When it meets the maximum core twice, its step is smaller than the step of the core. Move every core site one step towards the mark. The images lie outside the core and the two sides share at most the mark itself. Thus the two extreme intervals together contain at most `k+1` core sites for defect at most `k`. [Injection](Erdos272/Counting/N2000/SplitSites.lean) · [Occupancy](Erdos272/Counting/N2000/SplitPivot.lean) · [Combining the credits before rounding](Erdos272/Certificates/N2000/SplitCharge.lean)

Multiples of four contribute zero to the Möbius sum. Removing their divisor counts preserves monotonicity of the accumulated error. Two estimates at block endpoints suffice for the successive bounds on the root coordinate. [Modified row estimate](Erdos272/Counting/N2000/SplitRow.lean) · [Endpoint bounds](Erdos272/Arithmetic/N2000/SplitError.lean) · [Projections](Erdos272/Retention/N2000/SplitAxes.lean)

## The window from 2100 to 2299

This proof covers `2100 ≤ N ≤ 2299` and invokes the [previous result](Erdos272/Global/N2300/Global2300.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N2100/Global2100.lean)

Fix two anchors at distance `g`. If a trace omits part of the progression at the gcd of two of its steps, no other trace can contain that entire progression. The intersection would force the missing points back into the first trace. Thus at each divisor `q` one takes the larger of the missing-gcd cost and the cost for changes of step after subtracting `φ(q)` primitive sites. This bounds the total by 324 for `g < 2300`. Nineteen bands cover cut sizes 14 to 113. [Trace bound](Erdos272/Counting/N2100/ExclusivePair.lean) · [Divisor bound](Erdos272/Arithmetic/N2100/ExclusiveWeight.lean) · [Cut estimates](Erdos272/Certificates/N2100/ExclusiveBands.lean)

Two incompatible steps are distinct and both orders identify the same member uniquely. This gives a factor of two on the sum of squared divisor counts in the crossing argument. [Ordered pairs](Erdos272/Counting/N2100/ExclusiveWitness.lean) · [Orientation](Erdos272/Retention/N2100/ExclusiveStart.lean)

The sum of the row errors is nondecreasing in the root coordinate. Evaluate it only at block endpoints using the divisor summatory function. Keep the harmonic contribution of the first few steps separate from the tail. A direct bound on `3L+2W`, where `W=L+N-R`, avoids adding the separate maxima of `L` and `W`. This gives the hypotheses of the [clipped matching](Erdos272/Retention/N2300/ClippedHall.lean). [Row errors](Erdos272/Arithmetic/N2100/ExclusiveError.lean) · [Projections](Erdos272/Retention/N2100/ExclusiveAxes.lean)

## The window from 2300 to 2599

This proof covers `2300 ≤ N ≤ 2599` and invokes the [previous result](Erdos272/Global/N2600/Global2600.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N2300/Global2300.lean)

Fifteen bands cover cuts of sizes 15 through 113 at weight 2400. At the common root the middle estimate retains both the harmonic correction in the row error and a term proportional to `L (L − c)`. With these gains the five lower bounds for the relative size of an avoider are 0.201, 0.265, 0.370, 0.502 and 0.612. [Cut estimates](Erdos272/Certificates/N2300/ClippedBands.lean) · [Row errors](Erdos272/Arithmetic/N2300/ClippedError.lean) · [Middle region](Erdos272/Counting/N2300/ClippedMiddle.lean) · [Endpoints](Erdos272/Retention/N2300/ClippedAxes.lean)

For a subfamily of windows with left extent `h ≥ 2` and right extent `M > B`, clip the windows at `B`. Filling the clipped staircase to its bounding rectangle loses at most one primitive pair per missing cell. The longest window supplies additional positive pairs beyond `B`. Counting them separately leaves a quadratic in `M`. After completing the square only the cases `6 ≤ B ≤ 19` require a check over the admissible heights. For `B ≥ 20` the row estimate suffices. [Rectangle](Erdos272/Counting/N2300/ClippedDemand.lean) · [Inequality](Erdos272/Arithmetic/N2300/ClippedLoss.lean) · [Matching](Erdos272/Retention/N2300/ClippedHall.lean)

## The window from 2600 to 2999

This proof covers `2600 ≤ N ≤ 2999` and invokes the [previous result](Erdos272/Global/N3000/Global3000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N2600/Global2600.lean)

Nine bands cover the intermediate cut sizes from 16 to 113 with weight 2700. For the common-root argument, excluding the central factor pairs divisible by 2 or 3 gives two divisor moment bounds at 2800 and 3000. [Weighted charge](Erdos272/Certificates/N2600/FrontierCharge.lean) · [Divisor moment](Erdos272/Retention/N2600/FrontierStart.lean)

On the two axes of a staircase use the finite lower estimate for the summatory totient. For mixed pairs apply partial summation to the decreasing heights against `φ(i)/i`. The diagonal can cost a pair only in the first row. The same surplus estimate works with three different multiples of demand. One applies to rooted families. The other two raise the minimum size among members avoiding the root above `0.62 N`. [Staircase estimate](Erdos272/Counting/N2600/FrontierSurplus.lean) · [Quadratic estimates](Erdos272/Counting/N2600/FrontierHeight.lean) · [Density](Erdos272/Retention/N2600/FrontierAxes.lean)

The inequality `15 L + 8 (L + N − R) ≤ 8 N` leads to `15 (A + H) < 8 B + 15` after division by an active spacing at most `L − c`. For right extents from 7 to 71 a block of at most six rows at a time pays the required number of pairs. For larger extents the staircase surplus covers the full rectangle of excluded pairs. [Rounding](Erdos272/Retention/N2600/FrontierRatio.lean) · [Short rows](Erdos272/Arithmetic/N2600/FrontierRows.lean) · [Rectangle](Erdos272/Counting/N2600/FrontierRoom.lean)

## The window from 3000 to 3399

This proof covers `3000 ≤ N ≤ 3399` and invokes the [previous result](Erdos272/Global/N3400/Global3400.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N3000/Global3000.lean)

The first empty-kernel cut uses the interval coverage estimate with weight 3060. Eight bands cover the intermediate cut sizes from 17 to 113. The common-root proof uses a single divisor moment bound at 3400. The hyperbola identity reduces the outer sum to 58 terms, and pairs with both central factors even can be discarded. [Weighted count](Erdos272/Certificates/N3000/LatticeUpper.lean) · [Divisor moment](Erdos272/Retention/N3000/LatticeStart.lean)

An even-step progression through the root forces all progressions of step two to have the parity of the root. If there is no such rooted progression, the first estimate omits steps 12, 14, 16, 18 and 20 from the tail. The later estimates use smaller even steps. Two passes when the maximum step is two raise the minimum size of a member avoiding the root above `0.501 N`. This leaves only intervals among the progressions avoiding the root. [Parity](Erdos272/Retention/N3000/LatticeExterior.lean) · [Quadratic bounds](Erdos272/Arithmetic/N3000/LatticeSquare.lean) · [Iteration](Erdos272/Retention/N3000/LatticeAxes.lean)

For a subfamily of normalized windows of left extent `h` and right extent `M`, every discarded pair has one coordinate below `A` and the other above `B`. At most `(A + h)(M − B)` distinct pairs are lost when `M > B`. For `h ≥ 2` and `M ≥ 162` the staircase bound covers this loss by completing a square. The shorter windows use blocks of at most six rows. [Rectangle estimate](Erdos272/Counting/N3000/LatticeRoom.lean) · [Small rows](Erdos272/Arithmetic/N3000/LatticeRows.lean) · [Matching](Erdos272/Retention/N3000/LatticeHall.lean)

## The window from 3400 to 3999

This proof covers `3400 ≤ N ≤ 3999` and invokes the [previous result](Erdos272/Global/N4000/Global4000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N3400/Global3400.lean)

Write `K` for the number of members of step one and `W(x)` for the union of all such intervals through `x`, with `x` itself included. The sum of the sizes of these unions is at least `4K − 4N`. Indeed, discard at most `N` intervals whose right endpoint equals a common point. The remaining left and right endpoint sets are disjoint. Each endpoint set contributes its squared size, and each remaining interval contributes both orientations of its endpoint pair. [Coverage](Erdos272/Counting/N3400/CoverArea.lean) · [Sites](Erdos272/Counting/N3400/CoverSites.lean)

Each nontrivial union is covered by two intervals through the marked point. This limits how often that point can occur outside a largest progression. The resulting two bounds both give a term proportional to `K`. A change in the weight of the progression count cancels this term, so every interval length contributes in a single estimate. [Weights](Erdos272/Certificates/N3400/CoverCredit.lean) · [Cancellation](Erdos272/Certificates/N3400/CoverUpper.lean)

If a progression of step four contains the root, every progression of step two avoiding it has the same parity as the root. Otherwise the rooted count omits step four. This dichotomy strengthens the density estimate. In the final matching, row `r ≥ 2` loses at most `A − 1` coprime residues below `A` since zero is already excluded. Blocks of up to six consecutive rows supply the remaining pairs. [Parity](Erdos272/Counting/N3400/CoverParity.lean) · [Density](Erdos272/Retention/N3400/CoverAxes.lean) · [Rows](Erdos272/Arithmetic/N3400/CoverRows.lean) · [Matching](Erdos272/Retention/N3400/CoverHall.lean)

## The window from 4000 to 4499

This proof covers `4000 ≤ N ≤ 4499` and invokes the [previous result](Erdos272/Global/N4500/Global4500.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N4000/Global4000.lean)

Suppose a member is an interval of length at least 2200. When a point in this interval lies outside the chosen progression of a marked member, at most `k + 1` sites of that progression can lie in the interval. Counting the remaining sites bounds both the first and second occurrences of this point for each step. If no such interval occurs, the unit-step class has at most 2,421,100 members. Lowering the price from 3280 to 2624 then saves 470,000,000 in the weighted count. [Outside sites](Erdos272/Counting/N4000/IntervalSites.lean) · [Marks](Erdos272/Counting/N4000/IntervalMarks.lean) · [Price](Erdos272/Certificates/N4000/IntervalUpper.lean)

In the common-root case every member avoiding the root has size greater than `0.62 N`. Among omitted members, at most `N/30` have no progression of size `3N/5` or more. The others share two central consecutive points, which suffice to recover their private points. [Density](Erdos272/Retention/N4000/IntervalAxes.lean) · [Exceptions](Erdos272/Counting/N4000/IntervalKernel.lean) · [Restoration](Erdos272/Retention/N4000/IntervalCommon.lean)

For each subfamily in Hall's condition, choose a window reaching furthest to the right. It supplies all positive rows above a cut chosen for that subfamily. Summing Euler's totient over blocks of up to four consecutive rows compensates for the smaller values at multiples of six. The short windows use disjoint witnesses below the cut. [Totient sums](Erdos272/Arithmetic/N4000/IntervalRows.lean) · [Hall's condition](Erdos272/Retention/N4000/IntervalHall.lean)

## The window from 4500 to 4999

This proof covers `4500 ≤ N ≤ 4999` and invokes the [previous result](Erdos272/Global/N5000/Global5000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N4500/Global4500.lean)

Fix two anchors and let `g` be their distance. Write `W` for the shared sites and `C` for the number of traces on `W` that are not progressions. When the step `g/q` occurs between the anchors, the sites with reduced denominator `q` contribute `φ(q)` distinct points. Different denominators have disjoint contributions. At most `2ω(q)` changes of step can use this denominator, one for each prime factor and side. There is also at most one missing gcd for each divisor. [Sites](Erdos272/Counting/N4500/PrimitiveSites.lean) · [Trace count](Erdos272/Counting/N4500/PrimitivePair.lean)

Grouping by prime exponents gives `∑_{q ∣ g} (5 + max(0, 10ω(q) − φ(q))) ≤ 500` when `1 ≤ g ≤ 4999`. Thus `5C ≤ |W| + 500`. Together with `C ≤ |W|` this bounds the sum of defects truncated at `1 ≤ k ≤ 5` by `N + 125(k − 1)`. [Weighted sum](Erdos272/Arithmetic/N4500/PrimitiveWeight.lean) · [Two transversals](Erdos272/Counting/N4500/PrimitiveMass.lean)

In the common-root argument a sharper harmonic estimate pushes the density of every avoiding member above 69%. Its trace on the common interval contains two specified consecutive points. An omitted nonprogression therefore has a private point outside the union of the avoiding intervals. Boundary codes lie in that union except for at most three values. This lets both counts use the same ground. [Density](Erdos272/Retention/N4500/PrimitiveAxes.lean) · [Private points](Erdos272/Counting/N4500/PrimitiveReturn.lean) · [Boundary codes](Erdos272/Counting/N4500/PrimitiveBoundary.lean)

## The window from 5000 to 5599

This proof covers `5000 ≤ N ≤ 5599` and invokes the [previous result](Erdos272/Global/N5600/Global5600.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N5000/Global5000.lean)

Fix two anchors `x < y`, write `g = y − x`, and take `W` to be the sites shared by at least two members of this class. On a trace in `W`, a shared point comes with an entire progression through the anchors. If the trace fails to be an arithmetic progression, either two available steps have a missing gcd between the anchors, or the progression changes step by a prime factor on one side. Two distinct traces cannot witness the same obstruction because their intersection is a progression. [Geometry](Erdos272/Counting/N5000/EdgeGeometry.lean) · [Existence](Erdos272/Counting/N5000/EdgeFailure.lean)

The number of such traces is at most `∑_{t ∣ g} (1 + 2ω(t)) ≤ 356` for `g ≤ 5599`. Here `ω` counts distinct prime factors. Grouping the divisors by their prime exponents proves the uniform bound. Outside `W` the sites are disjoint, so the sum of defects truncated at `k ≥ 1` is at most `N + 356(k − 1)` for the whole class. [Arithmetic](Erdos272/Counting/N5000/EdgeWeight.lean) · [Pair bound](Erdos272/Counting/N5000/EdgePair.lean) · [Cut estimate](Erdos272/Counting/N5000/EdgeMass.lean)

For a common root, the two endpoint estimates distinguish steps up to `m` from the remaining progressions through the root. Combining the quadratic estimates and checking the two endpoints of the root coordinate gives successive density bounds of 42%, 51%, 62% and 68%. The final matching uses `8L + N − R ≤ N + 7c` and `17L ≤ 5(R − c − d)` for `d ≤ L − c`. [Quadratics](Erdos272/Arithmetic/N5000/EdgeSquare.lean) · [Density](Erdos272/Retention/N5000/EdgeAxes.lean) · [Row supply](Erdos272/Retention/N5000/EdgeRatio.lean)

## The window from 5600 to 5999

This proof covers `5600 ≤ N ≤ 5999` and invokes the [previous result](Erdos272/Global/N6000/Global6000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N5600/Global5600.lean)

Fix anchors `x < y` and write `D = y − x`. A third point shared by two members is of the form `x + Di/q` with `q ∣ D` and `q < a`, where `a` bounds the core length. If `g ∣ D`, the possible numerators for `q` span at most `w = 1 + floor(5999q/g)` consecutive integers. For `q > 1` and a chosen divisor `p > 1` of `q`, at least `floor(w/p)` of those integers are inadmissible. [Numerator bound](Erdos272/Counting/N5600/GridSpacing.lean)

The proof maintains a common period `g`. If `q` does not divide the separation, no multiple of `q` can occur. Otherwise replace `g` by `lcm(q,g)` and discard each `m` with `lcm(m,g) > 5999`. A branch ends when all remaining charges fit. This yields a bound of 712 sites at core length 60. [Induction](Erdos272/Counting/N5600/GridTree.lean) · [Width](Erdos272/Counting/N5600/GridWidth.lean) · [Transversal estimate](Erdos272/Counting/N5600/GridMass.lean)

For a common root, two density bounds of 35% and 44% first restrict the step and then confine the endpoints of progressions of step two to strips of width at most `floor(3N/25) + 2`. The count of such progressions is at most `N²/250`. After the remaining progressions are shown to be intervals, the density exceeds 66.3%. The joint inequality `8L + (N − R) ≤ N + 7c` provides enough rows for the final matching. [Strips](Erdos272/Counting/N5600/GridTight.lean) · [Projections](Erdos272/Retention/N5600/GridAxes.lean) · [Matching](Erdos272/Retention/N5600/GridMatching.lean)

## The window from 6000 to 6499

This proof covers `6000 ≤ N ≤ 6499` and invokes the [previous result](Erdos272/Global/N6500/Global6500.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N6000/Global6000.lean)

Suppose the cut size is in `[l,r]`. Choose the smallest crooked member `V` and let `d = max(0,l − |V|)`. The first transversal has at most `v = r − d` points. If it meets a second transversal in `j` points with `1 ≤ j < v`, then `jr + (v − j)(r − j) ≤ v(r − 1) + 1`. This saves `d(r − 1)p` when each anchor pair costs `p`. All crooked members shorter than `l` contain the root. There are at most `rn` of them on a ground of size at most `n`. Grant a member of size `u < l` the credit `x + (l − u)y` with `rny ≤ (r − 1)p`. After the saving, the extra cost is at most `rnx`. A short member also qualifies for a mark of level `k` when its actual core has at least `l − k` points and its defect is at most `k`. [Transversals](Erdos272/Counting/N6000/SlideMass.lean) · [Marks](Erdos272/Counting/N6000/SlideMarks.lean) · [Member estimates](Erdos272/Certificates/N6000/SlidePoint.lean) · [Total cost](Erdos272/Certificates/N6000/SlideBands.lean)

On the common-root branch, successive density estimates of `189/500` and `46/100` reduce the possible progression steps. For `100c ≥ 13N` keep the negative contribution from the root coordinate in the projected inequality. Otherwise use a second active-class estimate and complete the square in the available span. Both cases force all avoiding progressions to be intervals. The final density exceeds `65.6%` and the width is at most `0.311N`. [Budgets](Erdos272/Counting/N6000/SlideObstruction.lean) · [Density](Erdos272/Retention/N6000/SlideDensity.lean) · [Projections](Erdos272/Retention/N6000/SlideAxes.lean)

## The window from 6500 to 6999

This proof covers `6500 ≤ N ≤ 6999` and invokes the [previous result](Erdos272/Global/N7000/Global7000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N6500/Global6500.lean)

For a core of size `a` charge the prime 2 first. The excluded pairs for an active odd prime `q` include at least `choose(⌊a/(2q)⌋,2)` pairs already excluded by 2. For even denominator the exceptional interval can be extended to half the core, giving the same saving. The resulting lower bound at `a = 60` is 1061. Its monotone minorant uses 1059 because the next value drops. [Parity](Erdos272/Core/N6500/RowParity.lean) · [Exceptional interval](Erdos272/Core/N6500/RowSieve.lean) · [Minorant](Erdos272/Core/N6500/RowUnit.lean)

Two small members of sizes at most `r` intersect in `j` points with `1 ≤ j < r`. Members meeting this intersection cost at most `jr` anchor pairs. The rest meet both disjoint differences, so the total is at most `jr + (r − j)² ≤ r² − r + 1`. For incongruent pivots of steps `d` and `2d`, the coarser mark has multiplicity at most one. Together with both actual span bounds this increases the saving per eligible pair from 5600 to 6281 when `N = 6500`, `a = 30`, `k = 1` and the size cap is 225. [Transversals](Erdos272/Counting/N6500/RowMass.lean) · [Pivots](Erdos272/Counting/N6500/RowPivot.lean) · [Charges](Erdos272/Certificates/N6500/RowCharge.lean)

Once all avoiding progressions are intervals, a factor of `6/5` in the active-class estimate removes the quadratic cost in the root position. A second density bound exceeds `65%`. For a long endpoint row `u` divisible by six, use row `u − 1` for its primitive pairs. Only keys coprime to six can carry two rows, and the totient bound for those keys covers both. The matching also shifts the short-row cutoff to avoid collisions. [Density](Erdos272/Retention/N6500/RowDensity.lean) · [Supply](Erdos272/Retention/N6500/RowRatio.lean) · [Hall's condition](Erdos272/Retention/N6500/RowHall.lean) · [Matching](Erdos272/Retention/N6500/RowMatching.lean)

## The window from 7000 to 7499

This proof covers `7000 ≤ N ≤ 7499` and invokes the [previous result](Erdos272/Global/N7500/Global7500.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N7000/Global7000.lean)

Let `a + 1` bound core lengths from below and `k` bound defects from above. Pair `d` and `2d` for `2da < N ≤ 2d(a + 2⌊(a + 1)/2⌋ − 3(k + 1))`. Suppose a single exterior point is marked twice at step `d` and once at step `2d` in aligned pivot classes. Restrict both finer cores to the residue of the coarser one. The three pairwise overlaps each cost at most `k + 1` sites. The resulting union would be larger than the available residue class. Two occurrences at step `2d` alone already require too much space. At `N = 7000`, `a = 30` and `k = 1` this increases the number of eligible pairs from 35 to 52. [Overlap](Erdos272/Counting/N7000/TripleSites.lean) · [Pivot classes](Erdos272/Counting/N7000/TriplePivot.lean) · [Sum](Erdos272/Counting/N7000/TripleSum.lean) · [Pairing](Erdos272/Counting/N7000/TripleBudget.lean)

On the rooted branch a first density bound forces all avoiding progressions to have step at most two. Repeating the estimate forces unit step. The final bounds include `25L ≤ 4N`, `L ≤ 1150`, `100w ≤ 27N` and `12(L − c) ≤ N`. If `u < 30030` misses any prime among 2, 3, 5 and 7, adjoining it to the prime factors gives `32u ≤ 143φ(u)`. In the remaining critical range the only possible multiples of 210 are 5250 and 5460. [Density](Erdos272/Retention/N7000/TripleDensity.lean) · [Projections](Erdos272/Retention/N7000/TripleAxes.lean) · [Ratio](Erdos272/Retention/N7000/TripleRatio.lean) · [Supply](Erdos272/Retention/N7000/TripleSupply.lean)

## The window from 7500 to 7999

This proof covers `7500 ≤ N ≤ 7999` and invokes the [previous result](Erdos272/Global/N8000/Global8000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N7500/Global7500.lean)

For anchors `x < y` write a shared site as `x + (y − x)i/q` with `q` dividing `y − x`. With a progression length cap `a` put `b = a − 1`. Inside `q − b ≤ i ≤ b`, a factor `p` divides exactly `M(p) = ⌊b/p⌋ + ⌊(b − q)/p⌋ + 1` numerators. For `q > 1` cancel either of two factors `p,r > 1` and add back `M(lcm(p,r))` in the count. For `a = 60` the spacing and prime power bounds leave at most 1143 possible sites. Eighteen weight lists cover cuts 26 through 67 on 116 ground intervals. [Cancellation](Erdos272/Counting/N7500/WeightSites.lean) · [Spacing](Erdos272/Counting/N7500/WeightSpacing.lean) · [Bounds](Erdos272/Counting/N7500/WeightWidth.lean) · [Cuts 30 through 33](Erdos272/Arithmetic/N7500/MiddleWeight.lean)

For a common root `c`, compare `5/3` times the size of each low-step class to its primitive pairs. Convexity reduces the density bound to two endpoint tests. Write `w = L + N − R`. The final projections give `5000L ≤ 767N` and `1000w ≤ 259N`. For the family `G` before restoration, accounting for the boundary codes gives `2|G| + c ≤ 2 binom(N,2) + 3`. Combining the middle prefix bound with the width estimate gives `4w ≤ N + 2c`. This suffices to restore at most `w − 1` omitted members. [Low steps](Erdos272/Counting/N7500/WeightHeight.lean) · [Projections](Erdos272/Retention/N7500/WeightAxes.lean) · [Supply](Erdos272/Retention/N7500/WeightSupply.lean) · [Restoration](Erdos272/Retention/N7500/WeightRestore.lean)

## The window from 8000 to 8499

This proof covers `8000 ≤ N ≤ 8499` and invokes the [previous result](Erdos272/Global/N8500/Global8500.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N8000/Global8000.lean)

Let `a + 1` be a lower bound on core length, `k` the defect limit and `s` the upper bound on member size. Pair `d` with `2d` when `2da < N ≤ 2d(a + ⌊(a + 1)/2⌋ − k − 1)`. If the two pivot points are congruent modulo `d`, restrict the finer core to the residue of the coarser one. A shared exterior point would leave at most `k + 1` common sites, forcing the union to exceed the available space on that line. If the residues differ, every cross-class meeting uses an exterior point on at least one side, so the smaller class has at most `4s` members. The saving is at least `max(0, N − 4sk)` per pair. The eligible interval is disjoint from its double. [Overlap](Erdos272/Counting/N8000/DoubleSites.lean) · [Pivot counts](Erdos272/Counting/N8000/DoublePivot.lean) · [Summation](Erdos272/Counting/N8000/DoubleSum.lean) · [Joint bound](Erdos272/Counting/N8000/DoubleBudget.lean)

Sixteen weight lists cover cuts 27 through 67 in 83 ground intervals. For the rooted case, the number of private triples in any nonprogression of size `s ≥ 470` is at least `61s²/240`. Restoring all deleted members containing the root keeps the avoiders unchanged and raises the size lower bound to `N²/2 − 9N` before choosing an orientation. The final projections use `H_N ≤ 9.67` and `L ≤ 1330`. [Cuts 32 through 35](Erdos272/Arithmetic/N8000/MiddleDouble.lean) · [Triples](Erdos272/Retention/N8000/DoubleAvoiders.lean) · [Orientation](Erdos272/Retention/N8000/DoubleStart.lean) · [Projections](Erdos272/Retention/N8000/DoubleAxes.lean) · [Recovery](Erdos272/Retention/N8000/DoubleCommon.lean)

## The window from 8500 to 8999

This proof covers `8500 ≤ N ≤ 8999` and invokes the [previous result](Erdos272/Global/N9000/Global9000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N8500/Global8500.lean)

Write `c` for the root and `b = N − R` for the right fringe. Once all progressions avoiding `c` have step one, each exterior progression of step `d ≥ 2` passes through `c` and starts strictly to its left. Including `c` in the left endpoint choices shows there are at most `⌊c/d⌋` actual choices. Thus the exterior count is at most `0.645 cb + c(H_c − 1)`. With `w = L + b` and `E` omitted members, if `b ≥ 2L/5 + 11` the quadratic has upper bound `10.7N + 30L − w + 882 + E`. Otherwise `w ≤ 7L/5 + 11` controls the mixed term directly. The two bounds imply `4w ≤ N` after the half-trace estimate `E + 1 ≤ w`. [Endpoint count](Erdos272/Counting/N8500/FibreExterior.lean) · [Quadratic](Erdos272/Retention/N8500/FibreProfile.lean) · [Projections](Erdos272/Retention/N8500/FibreAxes.lean) · [Recovery](Erdos272/Retention/N8500/FibreCommon.lean)

For the star case, completing a square in the coordinate extent gives the surplus `(|A| − 70000)/21` for each small step class `A`. In the empty-intersection case, 17 sets of weights cover cuts from 28 to 67 using 109 intervals of ground sizes. [Surplus](Erdos272/Counting/N8500/FibreExtent.lean) · [Summation](Erdos272/Counting/N8500/FibrePayment.lean) · [Cuts 32 to 35](Erdos272/Arithmetic/N8500/MiddleFibre.lean) · [Outer cuts](Erdos272/Arithmetic/N8500/OutsideFibre.lean)

## The window from 9000 to 9999

This proof covers `9000 ≤ N ≤ 9999` and invokes the [previous result](Erdos272/Global/N10000/Global10000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N9000/Global9000.lean)

Fix a common root `c` of the retained nonprogressions. The first two projections force unit steps among the progressions avoiding the root. At density above `61/100` a common central interval reduces the omitted count to `5N/6`. At width at most `133N/500` the density exceeds `633/1000`, so the half-trace estimate applies. [Central interval](Erdos272/Counting/N9000/EndpointKernel.lean) · [Density](Erdos272/Retention/N9000/EndpointDensity.lean) · [Projections](Erdos272/Retention/N9000/EndpointAxes.lean)

Every progression counted at the upper endpoint `L` must contain `c`, since otherwise it would reach `R > L`. The step therefore divides `g = L − c`. The number of choices is at most `L H_g ≤ L(13/12 + g/4)`. If the right fringe has length at least `2L/5 + 10`, the saving from using the root as the left endpoint bound absorbs `Lg/4`. Otherwise the width is less than `7L/5 + 10`. Both cases give width at most `N/4`. [Harmonic estimate](Erdos272/Counting/N9000/EndpointGap.lean) · [Quadratic inequality](Erdos272/Retention/N9000/EndpointProfile.lean) · [Recovery](Erdos272/Retention/N9000/EndpointCommon.lean)

In a marking estimate for members of core length at most `a` and defect at most `k`, each member has size at most `a + k`. This reduces the cost of counting exterior points at fixed step. Nine sets of weights cover cuts 29 through 67 in 85 intervals of ground sizes. [Marking estimate](Erdos272/Certificates/N9000/EndpointCharge.lean) · [Cuts 29 to 34](Erdos272/Arithmetic/N9000/LowerEndpoint.lean) · [Cuts 35 to 41](Erdos272/Arithmetic/N9000/MiddleEndpoint.lean) · [Cuts 42 to 67](Erdos272/Arithmetic/N9000/UpperEndpoint.lean)

## The window from 10000 to 10999

This proof covers `10000 ≤ N ≤ 10999` and invokes the [previous result](Erdos272/Global/N11000/Global11000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N10000/Global10000.lean)

Write `d` for the distance between two fixed points. For each reduced denominator `q` dividing `d`, the possible sites are spaced at least `d/q` apart. If `d ≥ l` this gives at most `1 + ⌊10999q/l⌋` sites for that denominator. Combine this with the bound on coprime numerators and group the denominators by their largest prime power. Five ranges of distances suffice. For progressions of length at most 60 the total falls to 1330. Eight sets of weights cover cuts from 30 to 67 in 67 intervals of ground sizes. [Spacing](Erdos272/Counting/N10000/SpacingSites.lean) · [Five ranges](Erdos272/Counting/N10000/SpacingWidth.lean) · [Cuts 30 to 41](Erdos272/Arithmetic/N10000/EarlyCuts.lean) · [Cuts 42 to 67](Erdos272/Arithmetic/N10000/LateCuts.lean)

For a common root `c` of the retained nonprogressions, the lower endpoint count uses length `N − c` and the terminal count uses `L − c`. The quadratic estimate now saves `14.4c`. A first density bound of `23/50` reduces the omitted count to at most `16N/5`. The next projection forces unit steps among progressions avoiding the root. Density then exceeds `61/100`. If the right fringe has length at least ten, using the root for the left endpoint bound raises the saving to `14.4L`. Otherwise the total width is less than `L + 10`. Both cases give width at most `N/4` and density above `5/8`, enough for the half-trace count and recovery. [Endpoint estimate](Erdos272/Retention/N10000/SpacingPrepare.lean) · [Projections](Erdos272/Retention/N10000/SpacingAxes.lean) · [Recovery](Erdos272/Retention/N10000/SpacingCommon.lean)

## The window from 11000 to 11999

This proof covers `11000 ≤ N ≤ 11999` and invokes the [previous result](Erdos272/Global/N12000/Global12000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N11000/Global11000.lean)

Let `s` be the size of a member and `a` its longest progression length. When `s ≥ l` and `a ≤ b`, the denominator interval from `b` to `l − 1` is contained in the interval from `a` to `s − 1`. For each denominator the number of translates increases with size. The resulting lower bound on private triples holds throughout each interval. At `l = 55` and `b = 25` it gives 10040 triples. Eleven sets of weights cover cuts 32 through 67 in 63 intervals of ground sizes. [Triple estimate](Erdos272/Certificates/N11000/SourceBands.lean) · [Cuts 32 to 44](Erdos272/Arithmetic/N11000/StartCuts.lean) · [Cuts 45 to 67](Erdos272/Arithmetic/N11000/EndCuts.lean)

When all retained members have a common root, a dyadic harmonic estimate reduces the minimum extent required for a surplus from 900 to 500. This reduces the fixed deduction per step class to 250000. [Extent](Erdos272/Counting/N11000/SourceExtent.lean) · [Step classes](Erdos272/Counting/N11000/SourcePayment.lean)

Otherwise, if all retained nonprogressions share a root, a first projection makes every avoider larger than half the ground. Private triples then bound the omitted count by `2.7N`. A second projection raises the avoider density above `127/200`, enough for the half-trace estimate at width `27N/100`. Substituting the new count gives width at most `N/4`. The totient inequality `77φ(u) ≥ 16u` for `u < 30030` completes the long-step supply. [Density](Erdos272/Retention/N11000/SourceDensity.lean) · [Projections](Erdos272/Retention/N11000/SourceAxes.lean) · [Supply](Erdos272/Retention/N11000/SourceSupply.lean) · [Recovery](Erdos272/Retention/N11000/SourceCommon.lean)

## The window from 12000 to 12999

This proof covers `12000 ≤ N ≤ 12999` and invokes the [previous result](Erdos272/Global/N13000/Global13000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N12000/Global12000.lean)

Fix two points `x < y` with distance `d`. Group each denominator `q ≥ 2` by its largest prime power `p^j`. A group contributes only if `p^j` divides `d`. Give it weight `floor(log₂(p⁴))`. The product of the primes over all available levels is `d`, so `d⁴ < 2⁵⁵` bounds the total weight by 54. For any nonnegative integer price `t`, pay `54t` plus each group's excess over its weight times `t`, and count `q = 1` separately. At 60 terms, `t = 22` reduces the bound from 2198 sites to 1755. [Weight bound](Erdos272/Counting/N12000/PowerCap.lean) · [Grouping](Erdos272/Counting/N12000/PowerBudget.lean) · [Two-point bound](Erdos272/Counting/N12000/PowerMass.lean)

Ten sets of weights cover cuts 33 through 67 in 67 intervals of ground sizes. [Certificates](Erdos272/Certificates/N12000/PowerBands.lean) · [Cuts 33 to 50](Erdos272/Arithmetic/N12000/FirstCuts.lean) · [Cuts 51 to 67](Erdos272/Arithmetic/N12000/FinalCuts.lean)

For a common root, compare the crossing estimates directly with the retained size. If every retained member contains the root, separate the first six common differences and bound the tail by a harmonic sum and a quadratic term. Otherwise count short progressions from both ends and use the same estimate for crossing progressions twice. The first application uses the left fringe. After ruling out nonunit progressions that miss the root, the second uses the root position itself. [Retained size](Erdos272/Retention/N12000/PowerStart.lean) · [Six differences](Erdos272/Retention/N12000/PowerStar.lean) · [Endpoint counts](Erdos272/Retention/N12000/PowerProfile.lean) · [Recovery](Erdos272/Retention/N12000/PowerCommon.lean)

## The window from 13000 to 13905

This proof covers `13000 ≤ N ≤ 13905` and invokes the [previous result](Erdos272/Global/N13906/Global13906.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N13000/Global13000.lean)

Fix two points `x < y` and put `d = y − x`. When no progression in a member has more than `a` points, any third point shared by two members containing the pair has the form `x + di/q` with `1 ≤ q < a`, `q` dividing `d` and `q − a + 1 ≤ i ≤ a − 1`. Cancelling common factors keeps both endpoint constraints. For `d < 25410` at most five distinct primes divide `d`. Assigning denominators to prime factors bounds the number of possible sites without testing each distance. At `a = 60` the bound falls from 3257 to 2198. [Coordinates](Erdos272/Counting/N13000/DivisorSites.lean) · [Prime factors](Erdos272/Counting/N13000/PrimeCap.lean) · [Counting the sites](Erdos272/Counting/N13000/DivisorBudget.lean) · [Two-point bound](Erdos272/Counting/N13000/DivisorMass.lean)

For cuts 35 through 70, ten sets of weights cover 55 intervals of ground sizes. [Certificates](Erdos272/Certificates/N13000/DivisorBands.lean) · [Cuts 35 to 52](Erdos272/Arithmetic/N13000/LowerCuts.lean) · [Cuts 53 to 70](Erdos272/Arithmetic/N13000/HigherCuts.lean)

When all retained members share a root, more than `3N` avoiders force one with at most `N/2` points. Its complement supplies the extra pairs needed in the star estimate. In the remaining common-root case the cost is convex in the root position. Applying the endpoint estimate twice raises the lower bound on avoider size from `61N/100` to `5N/8`. [Complement pairs](Erdos272/Retention/N13000/DivisorStar.lean) · [Density](Erdos272/Retention/N13000/DivisorDensity.lean) · [Width](Erdos272/Retention/N13000/DivisorAxes.lean)

## The window from 13906 to 15852

This proof covers `13906 ≤ N ≤ 15852` and invokes the [previous result](Erdos272/Global/N15853/Global15853.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N13906/Global13906.lean)

Each deleted member has more than `N/12` points, so it contributes at least `N²/576` private triples. This limits the number deleted to `96N`. For a family of members that are not progressions and all have more than `61N/100` points, split by the length of a longest progression. The central interval controls lengths at least `3N/5`. For shorter lengths, splitting again at `2N/5` gives at least `5N²` private triples per member, so the total family has at most `5N/6` members. [Deletion](Erdos272/Retention/N13906/FringeStart.lean) · [Dense family](Erdos272/Counting/N13906/FringeKernel.lean)

Counting small progressions before bounding the combined width retains the term `−2N+L−2c`. With width below `28N/100`, each member avoiding the root has more than `5N/11` points. At most `13N/4` such members were deleted. Substituting this bound gives width below `N/4`. [Avoider count](Erdos272/Retention/N13906/FringeCost.lean) · [Width proof](Erdos272/Retention/N13906/FringeAxes.lean)

For cuts 36 through 70, thirteen sets of weights cover 157 intervals of ground sizes. Lean checks the integer charges and endpoints. [Cuts 36 to 44](Erdos272/Arithmetic/N13906/LowBands.lean) · [45 to 52](Erdos272/Arithmetic/N13906/MiddleBands.lean) · [53 to 58](Erdos272/Arithmetic/N13906/HighBands.lean) · [59 to 70](Erdos272/Arithmetic/N13906/UpperBands.lean)

## The window from 15853 to 17999

This proof covers `15853 ≤ N ≤ 17999` and invokes the [previous result](Erdos272/Global/N18000/Global18000.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N15853/Global15853.lean)

Suppose none of the members is an arithmetic progression and every member has more than `5N/8` points. A progression of length at least `3N/5` contains the central fifth of the ground. At most `4N/5` members can contain that interval. Each remaining member has more than `N/40` points outside its longest progression. Its intersection with another member supplies more than `N/4` progression points. These two estimates force at least `5N²` private triples per remaining member. This adds at most `N/30` members, bringing the bound to `5N/6`. [Dense family lemma](Erdos272/Counting/N15853/DenseKernel.lean)

In the common-root case a preliminary bound of `27N/100` on the combined width forces each avoider to have more than `4N/9` points. Counting private triples reduces the number of omitted avoiders to at most `7N/2`. Applying the width estimate again gives the required `N/4`. [Avoider count](Erdos272/Retention/N15853/OmittedCost.lean) · [Width proof](Erdos272/Retention/N15853/DenseAxes.lean)

For cuts 38 through 76 the proof uses ten sets of weights at price 13000. It checks each pointwise inequality once and uses chord bounds over 47 intervals of ground sizes. [Certificate reuse](Erdos272/Certificates/N15853/DenseBands.lean) · [Cuts 38 to 56](Erdos272/Arithmetic/N15853/FirstBands.lean) · [Cuts 57 to 76](Erdos272/Arithmetic/N15853/LaterBands.lean)

## The window from 18000 to 18647

This proof covers `18000 ≤ N ≤ 18647` and invokes the [previous result](Erdos272/Global/N18648/Global18648.lean) for all larger grounds. [Assembly for this range](Erdos272/Global/N18000/Global18000.lean)

Fix two points common to a subfamily in which the largest arithmetic progression in each member has at most `a` terms. Any third point shared by two members is in their intersection, a progression. Write the relative position of the middle of the three ordered points as a reduced fraction `i/q`. Then `2 ≤ q < a`. The fraction and the position of the third point determine it uniquely. Including the two fixed points, there are at most `W(a) = 2 + 3 ∑_{2 ≤ q < a} φ(q)` candidate sites. [Primitive fractions](Erdos272/Counting/N18000/AnchorSites.lean)

Restrict the members to those sites. Their intersections are unchanged. The traces that are not progressions are distinct and obey the two-point capacity bound on the restricted ground. When a trace is a progression, at least `e` points lie outside the candidate sites, where `e` is the member size minus the length of its longest progression. These outside points are private. Hence the sum of `min(k,e)` is at most `N + (k − 1)W(a)` for `k ≥ 1`. [Weighted bound](Erdos272/Counting/N18000/AnchorMass.lean)

The same price of 15000 applies to the members and their triple budgets, so the population term cancels. Eight certificates suffice for all cuts from 41 through 76. For the common-root case, an avoider with at most half the ground gives a large complement. If all avoiders are larger and none is a progression, counting private triples bounds their number by `3N`. [Certificates](Erdos272/Certificates/N18000/AnchorCertificate.lean) · [Common root](Erdos272/Retention/N18000/LowerStart.lean)

## The window from 18648 to 18729

This window covers `18648 ≤ N ≤ 18729`. For larger grounds the proof uses the previous assembly from 18730, the affine window from 19043, and the large-order theorem from 40000. [Assembly for this range](Erdos272/Global/N18648/Global18648.lean) · [Proof from 18730](Erdos272/Global/N18730/Global18730.lean) · [Proof from 19043](Erdos272/Global/N19016/CompressedResult.lean)

Fix a common difference and a point outside the chosen maximum progression of each member, but inside the member. If each progression has at least `a + 1` points and each member has at most `k` exterior points, the progressions overlap in at most `k + 1` sites. Remove their first `k + 1` sites. Two remaining parts that meet would share that site and its `k + 1` predecessors in the original progressions. Thus the parts are disjoint, and at most `floor(N / (a − k))` members use this exterior point when `a > k`. [Packing lemma](Erdos272/Counting/N18648/SharedMark.lean) · [Sum over common differences](Erdos272/Counting/N18648/StrideBudget.lean) · [Weighted estimate](Erdos272/Capacity/N18648/StridePrice.lean)

At `N = 18729` and cut 49 the old population chain fell short of the anchor bound by 594 members. For tariff 20 the new estimate reduces the rounded charge from 166707795301 to 159420302135. The revised chain reaches the full population bound `2353(N − 2)` across the window. The 23 cuts from 43 through 65 use 102 population intervals and 44 ground intervals in total. Cuts 41 and 42 each use one affine estimate. [Price checks](Erdos272/Certificates/N18648/StrideCertificate.lean) · [Cuts 43 to 50](Erdos272/Arithmetic/N18648/TrimmedRows.lean) · [Small and large cuts](Erdos272/Arithmetic/N18648/OuterBands.lean)

## The window from 18730 to 19042

At `N = 18817` and first cut 50, the two critical overlap tests both reach intersection size 40. Each common point saves `choose(50, 2) = 1225`. The resulting bound for the number of nonprogression members is `2100 × 18815 − 49000 = 39462500`, which is 30185 below `2099 × 18815`. For the full window, shortening three overlap intervals leaves six pairs of size and defect below the required credit. One exterior-point rule of weight 1989 covers all six. On the original ground the revised certificate covers population coefficients from 2099 to 2122 in one step. [Intersection bound](Erdos272/Counting/N18730/Intersection50.lean) · [Revised credits](Erdos272/Arithmetic/N18730/RepricedColumns.lean) · [Population step](Erdos272/Arithmetic/N18730/RowsCut50.lean)

At first cut 53, shortening one overlap interval affects only size 52 and defect 6. Lowering the required credit from 8000 to 7988 pays for this cell. For the 23 cut sizes from 43 through 65, 115 population intervals suffice, with costs checked at the endpoints of 103 ground intervals across the schedules. At cut 49 the existing first-hit estimate bounds the number of nonprogression members by `2353N − 116474`, so its schedule can stop at coefficient 2348. Three ranges cover larger cuts. [Cut 53](Erdos272/Arithmetic/N18730/RowsCut53.lean) · [Cut 49](Erdos272/Arithmetic/N18730/RowsCut49.lean) · [Larger cuts](Erdos272/Arithmetic/N18730/LargeBands.lean)

For cuts up to 42, an actual nonprogression omitter gives `|H| + 73228 ≤ 1723N` for the nonprogression subfamily. Combining the full saving with the separate count of 41-point progressions closes the small-cut case from 18730. For each common difference those progressions share a point, giving at most 41 possible starts. The earlier minimum-size-41 estimate applies from 18317. [Small cuts](Erdos272/Counting/N18730/Small42.lean) · [Fixed-length count](Erdos272/Counting/N18818/ShortLayer.lean) · [Earlier minimum-size estimate](Erdos272/Counting/N18818/SmallCut.lean)

At `N = 18978` and first cut `m = 47`, write `i` for the intersection size of two members of size at most 52. On `18 ≤ i ≤ 39` the quadratic `47i + (52 - i)²` is at most 2002. Each point of the intersection saves `choose(47, 2) = 1081` in the count of nonprogression members. Even the smallest saving, `18 × 1081 = 19458`, exceeds one population unit `N - 2 = 18976` by 482. Thus population level 2001 already excludes the entire interval. A separate Lean declaration checks the step from 2001 to 2002 directly. [Intersection bound](Erdos272/Counting/N18863/IntersectionDebit.lean) · [Population step](Erdos272/Arithmetic/N18863/LowerCutRows.lean)

Fix a common point of a family of short nonprogression members and remove it from each member. When the total number of nonprogression members exceeds the two endpoint bounds of a convex quadratic, two transversals rule out intermediate intersection sizes. Two remaining sets that meet then overlap in more than half the maximum remaining size, so meeting is transitive. Each class has at most twice as many members as sites in its union, by the two-point capacity bound. The classes use disjoint sites, giving at most `2N` members in total. [Packing proof](Erdos272/Counting/N18979/PetalPacking.lean) · [Intersection bounds](Erdos272/Counting/N18979/RootedLayer.lean)

At a first cut of size `m`, all crooked members of size less than `s ≤ m` have a common point. When `s > m`, the points of one actual member of size `m` give at most `m` rooted covers. Three revised tariffs adjust the credits for short members and reuse the established bounds from size 54 onward. The preceding 18863 proof used 108 population intervals and 70 ground intervals. The population schedules use affine interpolation between endpoints. [Tariff revision](Erdos272/Certificates/N18863/LocalTariff.lean) · [Schedule soundness](Erdos272/Certificates/N18863/OverlapWindow.lean) · [Larger cuts](Erdos272/Arithmetic/N18863/LargeOverlapCuts.lean) · [Affine interpolation](Erdos272/Counting/N19016/AffineWindow.lean)

In the common-root case, the bounds on the left endpoint and the width imply that every deleted member avoiding the root has size greater than `5N/8`. This gives one recovery argument for both windows. The earlier [19016 assembly](Erdos272/Global/N19016/Global19016.lean) records the preceding initial window. [Density from the two geometric bounds](Erdos272/Retention/N19016/RootFromAxes.lean)

## The previous 19227 assembly

[Global/N19227/Global19227.lean](Erdos272/Global/N19227/Global19227.lean) proves the upper bound on the original family for every `N ≥ 19227`. The matching construction yields the exact value and an optimal family.

- For `19227 ≤ N ≤ 20257`, the proof splits on whether the retained nonprogression members have a common point. [RootedFamily20258.lean](Erdos272/Global/N20258/RootedFamily20258.lean) handles the common-point case. It bounds an entirely rooted retained family directly and otherwise restores the original family from a one-sided start.
- [Unrooted19227.lean](Erdos272/Global/N19227/Unrooted19227.lean) uses the first sparse cutoff in the other case. Arithmetic certificates for `19227–19682` reuse individual price proofs and check population bands against the ground interval endpoints. The [bridge](Erdos272/Global/N19227/CutBridge19227.lean) reuses the same cutoff argument and price tables over `19683–20257`.
- [Global20258.lean](Erdos272/Global/N20258/Global20258.lean) covers `N ≥ 20258`. Its finite-window argument connects to [Global40000.lean](Erdos272/Global/N40000/Global40000.lean) and the larger-order proofs.

## The large-order part of the paper

1. [Construction/Construction45.lean](Erdos272/Construction/Construction45.lean) proves the matching construction for every positive `N`.
2. [Resources/StarBound30.lean](Erdos272/Resources/StarBound30.lean) assembles the common-point upper bound from intrinsic private pairs and the complete staircase inequality.
3. [Counting/MiddleDeficit52.lean](Erdos272/Counting/MiddleDeficit52.lean) prepares the same original family, possibly reflected, with a root for retained crooked members and an endpoint deficit.
4. [Global/EndpointStability53.lean](Erdos272/Global/EndpointStability53.lean) derives the explicit logarithmic and geometric payments for every `N ≥ 2^49`.
5. [Global/NonInterval53.lean](Erdos272/Global/NonInterval53.lean) forces all retained members avoiding that root to be intervals.
6. [Retention/Terminal36.lean](Erdos272/Retention/Terminal36.lean) and [Retention/JointFringe44.lean](Erdos272/Retention/JointFringe44.lean) count the retained family and restore the deleted members using their common long core.
7. [Global/GlobalUpper53.lean](Erdos272/Global/GlobalUpper53.lean) assembles the original-family large-order theorem.

## The earlier 200000 theorem

[Global/N200000/Global200000.lean](Erdos272/Global/N200000/Global200000.lean) assembles the earlier theorem for every `N ≥ 200000`. Its public conclusions assume the numerical threshold and legality of the actual family.

1. [Core/N200000/CoreUnionSource200000.lean](Erdos272/Core/N200000/CoreUnionSource200000.lean) proves the longest-AP source for the actual member and step denominator.
2. [Core/N200000/MixedCore200000.lean](Erdos272/Core/N200000/MixedCore200000.lean) splits on the actual defect and combines that source with certified totient floors.
3. [Arithmetic/N200000/SourceQueryData200000.lean](Erdos272/Arithmetic/N200000/SourceQueryData200000.lean) records 150 source plans. The neighboring modules certify their finite prefixes, cleanup steps, and geometry.
4. [Resources/N200000/Layer200000.lean](Erdos272/Resources/N200000/Layer200000.lean) pays the actual near families. Its three source-payment modules include the empty initial potential layer.
5. [Global/N200000/CommonRoot200000.lean](Erdos272/Global/N200000/CommonRoot200000.lean) combines the three windows with the AP joint response and both remaining root branches.
6. [Retention/N200000/RecoveryChain200000.lean](Erdos272/Retention/N200000/RecoveryChain200000.lean) performs the two symbolic preparations, and [Restore200000.lean](Erdos272/Retention/N200000/Restore200000.lean) restores the original family.
7. Supporting windows are grouped under `N233811`, `N243614`, `N250262`, and `N291012` within the same mathematical topic directories.

Every project import names its physical path beneath this directory. Lake resolves the hierarchy directly. The six public definitions elaborate using their Mathlib imports alone, and the theorem proofs come from the project modules.

## Module and certificate organization

The sources use Lean 4.35's native `module` format, `public import` paths, and exposed public definitions. These definitions support the reductions used in kernel-checked arithmetic certificates and in the public model's definitional equality.

[Foundation/ProofTactics.lean](Erdos272/Foundation/ProofTactics.lean) gathers the tactics used by the combinatorial and arithmetic arguments. The mathematical theory imports appear in the modules that use them.

The staircase data's 757 declarations are grouped into 18 source files under [Certificates/Staircase249Data](Erdos272/Certificates/Staircase249Data). Their declaration payload is preserved byte for byte. [Foundation/Staircase249Data.lean](Erdos272/Foundation/Staircase249Data.lean) re-exports the declarations in their established namespace.

The prefix certificates use the arithmetic-only [PrefixChecks291012.lean](Erdos272/Arithmetic/N291012/PrefixChecks291012.lean) and [PrefixLookup291012.lean](Erdos272/Arithmetic/N291012/PrefixLookup291012.lean). The lookup and prefix certificates share the packed words in [TotientWords208.lean](Erdos272/Arithmetic/TotientWords208.lean). Their interpretation in the totient source is proved in [PrefixTableSound291012.lean](Erdos272/Arithmetic/N291012/PrefixTableSound291012.lean), including the identity with the established lookup.

## Build and check the proof

From this directory, run the following commands.

```sh
lake exe cache get
lake build
lake env lean tests/N290.lean
```

Use the committed Lean toolchain and Lake manifest. Finite certificates are discharged by ordinary Lean proof terms. `PublicResults.lean` prints the five public theorem types and their axiom dependencies, which use only `propext`, `Classical.choice`, and `Quot.sound`.

For a serial build with a Lean memory setting of 4096 MiB per invocation, run the following after fetching the mathlib cache.

```sh
lake env python check_public.py --memory 4096
```

The script follows ordinary imports and `import all` in dependency order and runs one single-threaded Lean process at a time. It caches project objects by source and dependency fingerprints in `.lake/checked-public`. A full build includes several thousand project modules and can take substantial time.

Run `lake env lean tests/N290.lean` after `lake build` to check the theorem on the public model, the 291 example in Section 6.5, and 17 values from `Value 290 = 41978` through `Value 699 = 244126`.

Run `lake env lean tests/N699.lean` to check both savings and the exact values 244126, 244825, 245526, 246227, 246929 and 247632 at 699 through 704.

Run `lake env lean tests/N704.lean` to check the public statements, the two charges at 706 and the exact values 247632, 248337, 249042 and 249748 at 704 through 707.

Run `lake env lean tests/N707.lean` to check the public statements, both intersection estimates and the exact values 249748, 250455, 251164 and 251873 at 707 through 710.

Run `lake env lean tests/N710.lean` to check the public statements, the exterior estimates and the exact values 251873, 252583 and 253294 at 710, 711 and 712.

Run `lake env lean tests/N712.lean` to check the public statements, the triple count of 212, the cut bounds and the exact values at 712, 713, 723 and 724.

Run `lake env lean tests/N724.lean` to check the preceding range, including `Value 724 = 261907` and `Value 735 = 269929`.

Run `lake env lean tests/N736.lean` to check the public statements, the cut bands, `Value 736 = 270664` and `Value 749 = 280314`.

Run `lake env lean tests/N750.lean` to check the previous range, the cut bands, `Value 750 = 281063` and `Value 763 = 290894`.

Run `lake env lean tests/N764.lean` to check the previous range, the cut bands, `Value 764 = 291657` and `Value 774 = 299345`.

Run `lake env lean tests/N775.lean` to check the previous range, the cut bands, `Value 775 = 300119` and `Value 799 = 319001`.

Run `lake env lean tests/N800.lean` to check the previous range, the cut bands, `Value 800 = 319800` and `Value 849 = 360189`.

Run `lake env lean tests/N850.lean` to check the previous range, the cut bands, `Value 850 = 361038` and `Value 899 = 403876`.

Run `lake env lean tests/N900.lean` to check the previous range, the cut bands, `Value 900 = 404775` and `Value 949 = 450064`.

Run `lake env lean tests/N950.lean` to check the previous range, the cut bands, `Value 950 = 451013` and `Value 999 = 498751`.

Run `lake env lean tests/N1000.lean` to check the previous range, the cut bands, `Value 1000 = 499750` and `Value 1049 = 549939`.

Run `lake env lean tests/N1050.lean` to check the previous range, the cut bands, `Value 1050 = 550988` and `Value 1094 = 598145`.

Run `lake env lean tests/N1095.lean` to check the previous range, the cut bands, `Value 1095 = 599239` and `Value 1119 = 625801`.

Run `lake env lean tests/N1120.lean` to check the previous range, the cut bands, `Value 1120 = 626920` and `Value 1159 = 671351`.

Run `lake env lean tests/N1160.lean` to check the previous range, the cut bands, `Value 1160 = 672510` and `Value 1199 = 718501`.

Run `lake env lean tests/N1200.lean` to check the previous range, the cut bands, `Value 1200 = 719700` and `Value 1263 = 797269`.

Run `lake env lean tests/N1264.lean` to check the previous range, the cut bands, `Value 1264 = 798532` and `Value 1309 = 856414`.

Run `lake env lean tests/N1310.lean` to check the previous range, the second cutoff, the cut bands, `Value 1310 = 857723` and `Value 1359 = 923101`.

Run `lake env lean tests/N1360.lean` to check the previous range, the step estimate and the cut bands, `Value 1360 = 924460` and `Value 1419 = 1006426`.

Run `lake env lean tests/N1420.lean` to check the previous range, the joint boundary count and the cut bands, `Value 1420 = 1007845` and `Value 1459 = 1063976`.

Run `lake env lean tests/N1460.lean` to check the previous range, the rectangle estimate and the cut bands, `Value 1460 = 1065435` and `Value 1499 = 1123126`.

Run `lake env lean tests/N1500.lean` to check the previous range, the divisor sum and the cut bands, `Value 1500 = 1124625` and `Value 1599 = 1278001`.

Run `lake env lean tests/N1600.lean` to check the previous range, the exceptional distance charges and the cut bands, `Value 1600 = 1279600` and `Value 1699 = 1442876`.

Run `lake env lean tests/N1700.lean` to check the previous range, the two divisor error bounds and the endpoint cut bands, `Value 1700 = 1444575` and `Value 1799 = 1617751`.

Run `lake env lean tests/N1800.lean` to check the previous range, the two divisor error bounds and the endpoint cut bands, `Value 1800 = 1619550` and `Value 1899 = 1802626`.

Run `lake env lean tests/N1900.lean` to check the previous range, the row error bounds and the two endpoint cut bands, `Value 1900 = 1804525` and `Value 1999 = 1997501`.

Run `lake env lean tests/N2000.lean` to check the previous range, the row error bounds and the two endpoint cut bands, `Value 2000 = 1999500` and `Value 2099 = 2202376`.

Run `lake env lean tests/N2100.lean` to check the previous range, the divisor charge and the two endpoint cut bands, `Value 2100 = 2204475` and `Value 2299 = 2642126`.

Run `lake env lean tests/N2300.lean` to check the previous range, the clipped rectangle inequality and the extreme cut bands, `Value 2300 = 2644425` and `Value 2599 = 3376751`.

Run `lake env lean tests/N2600.lean` to check the previous range, the staircase price and the short rows, `Value 2600 = 3379350` and `Value 2999 = 4496251`.

Run `lake env lean tests/N3000.lean` to check the previous range, the even-step saving and the small rows, `Value 3000 = 4499250` and `Value 3399 = 5775751`.

Run `lake env lean tests/N3400.lean` to check the previous range, the coverage bound and coprime rows, `Value 3400 = 5779150` and `Value 3999 = 7995001`.

Run `lake env lean tests/N4000.lean` to check the previous range, the row bound and the interval discount, `Value 4000 = 7999000` and `Value 4499 = 10119376`.

Run `lake env lean tests/N4500.lean` to check the previous range, the weighted divisor bound, `Value 4500 = 10123875` and `Value 4999 = 12493751`.

Run `lake env lean tests/N5000.lean` to check the previous range, the uniform divisor sum, `Value 5000 = 12498750` and `Value 5599 = 15673001`.

Run `lake env lean tests/N5600.lean` to check the previous range, the bound at core length 60, `Value 5600 = 15678600` and `Value 5999 = 17992501`.

Run `lake env lean tests/N6000.lean` to check the previous range, the eligibility of short members for marks, `Value 6000 = 17998500` and `Value 6499 = 21116876`.

Run `lake env lean tests/N6500.lean` to check the previous range, the parity sieve and the new row matching, `Value 6500 = 21123375` and `Value 6999 = 24491251`.

Run `lake env lean tests/N7000.lean` to check the previous range, the joint bound for three cores, `Value 7000 = 24498250` and `Value 7499 = 28115626`.

Run `lake env lean tests/N7500.lean` to check the previous range, the two-factor count and the 1143-site bound, `Value 7500 = 28123125` and `Value 7999 = 31990001`.

Run `lake env lean tests/N8000.lean` to check the previous range, the paired-step bound, `Value 8000 = 31998000` and `Value 8499 = 36114376`.

Run `lake env lean tests/N8500.lean` to check the previous range, the fixed-step endpoint count, `Value 8500 = 36122875` and `Value 8999 = 40488751`.

Run `lake env lean tests/N9000.lean` to check the previous range, the endpoint and harmonic estimates, `Value 9000 = 40497750` and `Value 9999 = 49987501`.

Run `lake env lean tests/N10000.lean` to check the previous range, the bound of 1330 sites, `Value 10000 = 49997500` and `Value 10999 = 60486251`.

Run `lake env lean tests/N11000.lean` to check the previous range, the 10040-triple estimate, `Value 11000 = 60497250` and `Value 11999 = 71985001`.

Run `lake env lean tests/N12000.lean` to check the previous range, the 1755-site bound, `Value 12000 = 71997000` and `Value 12999 = 84483751`.

Run `lake env lean tests/N13000.lean` to check the previous range, the 2198-site bound, `Value 13000 = 84496750` and `Value 13905 = 96671037`.

Run `lake env lean tests/N13906.lean` to check the previous range, the stronger density estimate, `Value 13906 = 96684942` and `Value 15852 = 125638989`.

Run `lake env lean tests/N15853.lean` to check the previous range, the dense family estimate, `Value 15853 = 125654842` and `Value 17999 = 161977501`.

Run `lake env lean tests/N18000.lean` to check the previous range, the two-point estimate, `Value 18000 = 161995500` and `Value 18647 = 173850643`.

Run `lake env lean tests/N18648.lean` to check the previous range, the cut-49 charge and the values `Value 18648 = 173869290` and `Value 18729 = 175383039`. Run `lake lean tests/N18730.lean` to check the earlier range, the cut-50 population step, and the values `Value 18730 = 175401768` and `Value 18817 = 177035041`. Run `lake lean tests/N18818.lean` to check the earlier range, the cut-42 estimate, and the endpoint values `Value 18818 = 177053858` and `Value 18862 = 177882807`. Run `lake lean tests/N18863.lean` to check the public statements, the population step at cut 47, and the exact values `Value 18863 = 177901669` and `Value 18978 = 180077498`. Run `lake env lean tests/N18979.lean` to check the public statements, the boundary value `Value 18979 = 180096476`, and both sides of an intersection threshold. Run `lake env lean tests/N19016.lean` for the earlier ranges and the two invalid certificate rows.
