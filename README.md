# Lean 4 proofs for "Which Goods to Price? Process-Level Convex Hull Pricing for Mining VPPs"

This repository machine-checks the structural results of the paper in Lean 4 with Mathlib.
There is no `sorry`, and every main result depends only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound` (see `Paper3lean/Check.lean`).

| Paper | Lean declaration | File |
|---|---|---|
| Proposition 1 (single adjustable stage: linear power prices exist) | `Prop1.linear_price_exists`, `Prop1.mine_best_response`, `Prop1.equilibrium_exists` | `Prop1.lean`, `Flow.lean`, `Potential.lean` |
| Proposition 2 (series stages: no linear power-price equilibrium) | `Prop2.no_linear_equilibrium`, `Prop2.profile_11_unique` | `Prop2.lean` |
| Lemma 1 (cost-aware Shapley–Folkman: at most m fractional mines) | `shapley_folkman_cost` | `Theorem2.lean` |
| Theorem 1 (mine-number-free bound, Steinitz) | `uplift_bound_unconditional`, `steinitz` | `Theorem1.lean`, `Steinitz.lean` |
| Theorem 2 (bound m·max Δᵢ under IDP) | `uplift_bound_idp` | `Theorem2.lean` |
| Theorems 1–2 for a tolerance band (power pricing) | `Band.uplift_bound_band`, `Band.uplift_bound_idp_band` | `Band.lean` |
| Lemma 2(i) (two mines: IDP) | `idp_two` | `Lemma1.lean` |
| Lemma 2(ii) (two mines, separable convex costs: zero gap) | `zero_gap_two` | `ZeroGap.lean` |
| Proposition 3 (IDP fails for three mines) | `idp_fails_three_mines` | `Prop3.lean` |
| Proposition 4 (price embedding: stage uplift and dual bound never worse than power) | `Embed.embed_holds`, `Embed.uplift_embed`, `Embed.transfer_embed`, `Embed.L_embed`, `Embed.total_uplift_embed`, `Embed.support_embed` | `Embed.lean` |
| Properties 1–2 and the band uplift inequality | `individual_rationality`, `spending_decomposition`, `total_uplift_band` | `Settlement.lean` |

Theorems 1–2 are stated in primal Dantzig–Wolfe form: for every (optimal) fractional solution
there is an integer solution within the stated cost. Identifying the master value with the
Lagrangian dual value `Z_LD` is standard LP duality and is not formalized here.

## Building

Install [elan](https://github.com/leanprover/elan), then

```
lake exe cache get
lake build
lake env lean Paper3lean/Check.lean
```

Toolchain: `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1`.

## License

Apache-2.0.
