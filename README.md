# Column counts across a cut with prescribed colour quotas

[中文成果说明](README.zh-CN.md) · [Paper with proofs](PAPER.md) · [Lean theorem index](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification](verification/check.txt)

Partition the vertices of an edge-coloured complete graph into sets $X$ and $Y$ with no rainbow cycle on either side. The column of a vertex in $Y$ records its edge colours to all vertices in $X$. We determine the order of the threshold for realizing every list of colour counts with a fixed limit on distinct columns. We also determine how many column types are needed when the number of vertices grows linearly with the number of colours.

## Fixed column budget

For every fixed integer $p\ge0$, the least starting order for at most $p$ column types is

$$
\Theta_p\left(k\left(\frac{k}{\ln k}\right)^{1/(p+2)}\right).
$$

At every order from the starting order onward, every ordered $k$-tuple of nonnegative counts summing to $\binom n2$ must have a realization. The partition can depend on the counts. [The theorem](Rainbow/Results.lean#L20) also covers a relaxation allowing vertex omissions, exceptions across the cut and overlapping monochromatic sets of arbitrary shape. The [adjacent levels separate](Rainbow/Gap.lean#L30) even between the strongest and weakest versions.

## Linear host size

For every fixed integer $C\ge640$, at $n=Ck$ the least number of column types sufficient for all histograms is [of order $\log k$](Rainbow/Linear.lean#L120). The lower bound uses one histogram against all group counts. Its [key inequality](Rainbow/Price.lean#L12) tests every palette against one small set of possible crossing totals.

## Implications for rainbow subgraphs

Each rainbow copy in the upper construction splits into two induced forests. On the second side the vertices with a common neighbour on the first must receive different labels from a common set of at most $p$ labels. [One colouring works simultaneously](Rainbow/Upper.lean#L90) for every target failing this test. These results address a structural realization problem motivated by [Wu–Yan, Question 1.5](https://arxiv.org/pdf/2309.05606#page=2). They leave the classification of individual graphs of degeneracy two open.

## Indivisible payments

[An exact criterion](Rainbow/Coins.lean#L48) and [a boundary example](Supplement/Boundary.lean) clarify the range of thresholds in a [2019 prefix argument](https://mathoverflow.net/questions/338888/dividing-a-chocolate-bar-into-any-proportions/345971#345971).

## Reproduce

Use Lean 4.19.0 with the [pinned packages](lake-manifest.json), Python 3.10+ and Git. With no package cache, prepare the mathlib imports first. Keep the committed manifest.

~~~sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.Card Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.Log Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
python verify.py
lake build Rainbow
python supplement.py
python demo.py
~~~

With compatible built dependencies use `python verify.py --packages PATH_TO_PACKAGES`. To reuse the compiled main library in the additional check, run `python supplement.py --packages PATH_TO_PACKAGES --build PATH_TO_MAIN_OLEANS`. The latter path contains `Rainbow.olean`. Each verifier accepts `--record` to regenerate its log after success. The finite demo uses no external packages.

| Check | Recorded result |
|---|---|
| [Fresh main build](verification/check.txt) | 37 modules, 120 named public lemmas and theorems, 530 distinct declarations including 425 theorem declarations |
| [Additional boundary case and combined replay](verification/boundary.txt) | 38 modules, 542 declarations including 437 theorem declarations |
| [Finite examples](verification/examples.txt) | 834 independent comparisons and seven parameter choices |

The main verifier compiles serially in an empty temporary directory, checks revisions and tracked package files, treats warnings as errors, audits the transitive axiom union and replays the project declarations in a fresh kernel environment with only external imports. The additional verifier builds the boundary example separately, then audits and replays the combined library. Both axiom unions consist of `propext`, `Quot.sound` and `Classical.choice`. The archived checks reuse built external dependencies. No external search or experimental output supplies a proof.

QingCaiA · 13 December 2026 · OpenAI Codex assisted with research, formalization, verification and writing. [MIT for code and CC BY 4.0 for the paper, documentation and reports](NOTICE.md). No peer review or global priority determination is claimed.
