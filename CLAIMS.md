# Statement and proof index

All new named results below are in `Rainbow.Tiers`. The pool definition `Absorbs` is in `Rainbow.Cuts`. [Paper](PAPER.md) · [Precise source imports](Rainbow.lean) · [Audit commands](Audit.lean)

## Definitions

| Mathematical input | Lean interface |
|---|---|
| Complete graph with labelled nonnegative counts | [Exact, Universal, Template](Rainbow/Template.lean). The colour function is symmetric. Diagonal values are ignored. The histogram counts unordered edges through twice their multiplicities. |
| Ordered mass, forbidden cycle | [pairs, mass, nbr, RingIn](Rainbow/Basic.lean). A cycle is injective up to its closing vertex and its edge colours are injective. |
| A cover of the crossing rectangle, its volume in a half-open interval and the weak property | [Cover, band, rect, Relaxed](Rainbow/Cover.lean), [allowance](Rainbow/Lower.lean). One orientation per crossing edge. |
| Uniform threshold for every intermediate property | [Starting, Between](Rainbow/Results.lean), [gauge, scale](Rainbow/Gauge.lean). The quantifier over properties follows the eventual quantifier. |
| Exact order $Ck$ and group count | [AtOrder](Rainbow/Linear.lean). This parameter uses all histograms at just that order. |
| Arbitrary graph, copy, forest division, conflicts | [Copy, HasCycle, Split](Rainbow/Transfer.lean). Vertices outside the specified finite set play no role. |

## Main results

| Statement | Lean declarations | Scope |
|---|---|---|
| Theorem A | [classification](Rainbow/Results.lean#L20), [template_order](Rainbow/Results.lean#L44), [relaxed_order](Rainbow/Results.lean#L53) | Least starting orders, common constants for each fixed $p$ |
| Strict separation | [gap](Rainbow/Gap.lean#L6), [separation](Rainbow/Gap.lean#L30) | An exact histogram for the weaker obstruction, with a stronger realization one level up |
| Theorem B | [linear_lower](Rainbow/Linear.lean#L60), [linear](Rainbow/Gap.lean#L49), [linear_order](Rainbow/Linear.lean#L120) | All fixed integer $C\ge2$ for necessity, $C\ge640$ for the matching pair of bounds |
| Rainbow graph transfer | [copy_split](Rainbow/Transfer.lean#L71), [simultaneous](Rainbow/Upper.lean#L90) | A single colouring for every graph violating the indicated division |
| Indivisible payments | [exact_cost](Rainbow/Coins.lean#L48), [boundary](Supplement/Boundary.lean) | Positive integer payments on any finite index set, and the failure of a truncated test for every $k\ge5$ |

## Lemmas and dependencies

| Paper step | Formal proof |
|---|---|
| Lemma 1, combining a cut with a new pool | [Absorbs, grow_aux, trim_aux, reserve_aux](Rainbow/Absorb.lean), [universal_plan](Rainbow/Stack.lean#L51). Relies on [clusters and stars](Rainbow/UpperCuts.lean), [splitSize](Rainbow/UpperSplit.lean), [save](Rainbow/UpperPotential.lean) and the large-balance estimates in [UpperGrowth](Rainbow/UpperGrowth.lean). |
| Successive absorption | [Rows](Rainbow/Rows.lean), [append](Rainbow/Stack.lean#L10), [stack](Rainbow/Stack.lean#L28). The width bound is proved with a free shift $j$. |
| Realizing all entries | [on_set](Rainbow/Realize.lean), [paint](Rainbow/Paint.lean#L159), [finite_upper](Rainbow/Upper.lean#L48), [upperSizes](Rainbow/UpperSizes.lean), [upper](Rainbow/Upper.lean#L81). |
| Lemma 2 | [cross_cost and Template.relax](Rainbow/Cover.lean), [interval_cost](Rainbow/Charge.lean#L11), [widths](Rainbow/Charge.lean#L56). |
| Lemma 3 | [big_star](Rainbow/Star.lean), [harmonic](Rainbow/Harmonic.lean), [inside](Rainbow/Inside.lean#L31). The two caps need no comparison. |
| Charge and discard | [volume](Rainbow/Charge.lean#L32), [profile_error](Rainbow/Lower.lean#L25), [obstruction](Rainbow/Lower.lean#L52). The general deficit is applied with the cost of omitted vertices. |
| One histogram at all scales | [prescribe and ladder](Rainbow/Ladder.lean#L57), [any_budget](Rainbow/AnyBudget.lean), [finite_lower](Rainbow/Lower.lean#L95), [lowerSizes](Rainbow/LowerSizes.lean), [lower](Rainbow/Lower.lean#L110). |
| Lemma 4 | [histogram](Rainbow/Histogram.lean#L8), [spectrum_card and mem_spectrum](Rainbow/Spectrum.lean), [price](Rainbow/Price.lean#L12). Inclusion and a cardinality upper bound on the search tree suffice. |
| Linearly many vertices | [linearSizes](Rainbow/LinearSizes.lean), [many_targets, misses and linear_lower](Rainbow/Linear.lean). Quotas are spaced arithmetically, whereas the proof for fixed $p$ uses geometric spacing. |

## Audit records

[Main build](verification/check.txt) includes a statement and axiom listing for each explicitly named public lemma and theorem plus selected proof terms. [Additional audit](Supplement/Audit.lean) prints the boundary case and payment criterion. [Combined check](verification/boundary.txt) repeats the transitive audit and kernel replay for all 38 modules. Counts of theorem declarations also include private and generated lemmas. [Finite illustrations](verification/examples.txt) have no role in the proofs.
