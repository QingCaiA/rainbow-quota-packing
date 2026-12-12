# Attribution and licensing

QingCaiA, *How many distinct columns does a prescribed colouring need?*, 13 December 2026. OpenAI Codex contributed research, proof design, Lean formalization, testing, literature comparisons and writing.

* Source code, scripts and configuration are © 2026 QingCaiA, [MIT](LICENSE).
* The paper, explanations and verification reports are © 2026 QingCaiA, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Credit QingCaiA, link [the source](https://github.com/QingCaiA/rainbow-quota-packing) and the licence, and indicate changes.
* External software and publications keep their own terms. No toolchain, dependency build cache, third-party paper or external repository history is distributed here.

## Provenance

The direct source is QingCaiA, [*A logarithmic correction for rainbow triangle chains with prescribed colour counts*, c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0), © 2026 QingCaiA. The MIT text is retained. The present exposition adapts material about cutting cliques, the harmonic estimate and reserve accounting under CC BY 4.0. Its [source notice](https://github.com/QingCaiA/rainbow-cactus-chains/blob/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0/NOTICE.md) traces the earlier [cactus](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233), [friendship](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c), [windmill](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043) and [cycle](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) dependencies, all under the same copyright and MIT terms.

Twelve unchanged proof modules supply the background machinery.

~~~text
AnyBudget Basic Bundle Counts Harmonic Star Trail UpperCuts
UpperGrowth UpperPlan UpperPotential UpperSplit
~~~

Realize drops an unused import. Absorb generalizes Reserve. Stack and Upper adapt parts of Reserve and PacketPlan. Paint adapts ModuleColor, and Transfer adapts Graph, EmbedGraph and SplitOne. Inside specializes an argument from PeelEnds. Gauge, UpperSizes, LowerSizes and LinearSizes adapt growth and rounding estimates from Scale, Width and Parameters. Ladder adapts the allocation of residual quotas in Quotas. Template uses the symmetry and count conventions from Simultaneous. The remaining modules develop the new cut criteria, their applications or the fixed-payment comparison described in [the literature review](PRIORITY.md).

The toolchain pins, Lake configuration, main verifier, replay code and Git text rules follow the source repository. The main audit list was regenerated. The supplementary verifier, audit and replay code are adapted to the additional boundary statement. The code in Coins and the supplement gives proofs of the specified fixed-payment results. The related 2019 argument is credited in the paper. No code from the external literature search is used.

## Dependencies

Lean and Lake packages are external dependencies. No vendored toolchain, dependency source, dependency build cache or third-party formal proof from the literature search is included. [The package manifest](lake-manifest.json) pins all nine package revisions. The package checkouts retain their own license files.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
