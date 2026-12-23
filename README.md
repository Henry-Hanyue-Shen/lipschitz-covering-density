# Covering density and the least number of samples in Lipschitz minimization

Lean 4 proofs and the figure program for *Covering Density and the Least Number of Samples in
Lipschitz Minimization* by Henry H. Shen.

Let `f` be an `M`-Lipschitz function on a box `D` with a Lipschitz gradient and all minimizers in the
interior, and let `m` be its minimum. The paper proves that the least number `N_f(ε)` of samples that
guarantee a point within `ε` of the minimum satisfies

```
N_f(ε) / J_ε → ν   as ε → 0,     J_ε = ∫_D (M / (f − m + ε))^d dx,
```

where `ν` is the least number of unit balls per unit volume in a covering of the space, and that one
deterministic method, which knows only `D`, the norm, `M` and `ε`, attains this number to first order.

## Main statements

The paper treats every `ℓ_p` norm with `1 ≤ p ≤ ∞`, in every dimension `d ≥ 1`. The Lean proofs hold
for every norm that is monotone in the absolute values of the coordinates and lies between the sup
norm and the `ℓ_1` norm (`BoxNorm`). The names ending in `_lp` (real `p ≥ 1`) and `_sup` (`p = ∞`)
specialize the results to the norms of the paper. All names are in the namespace `CoveringDensity`.

| Paper | Statement | Lean name | File |
|---|---|---|---|
| Theorem 1 | One sequential method, chosen before `f`, stops and returns a point within `ε` for every `M`-Lipschitz function. For every `f` with a Lipschitz gradient and interior minimizers, its number of samples and `N_f(ε)`, divided by `J_ε`, both tend to `ν` | `main_theorem`, `main_theorem_lp`, `main_theorem_sup` | `MainTheorem.lean` |
| Corollary 2 | The asymptotic number of samples for finitely many nondegenerate minimizers | `nondegenerate_minimizers`, `nondegenerate_minimizers_lp`, `nondegenerate_minimizers_sup` | `MainTheorem.lean` |
| Corollary 2, `d = 1` | `N_f(ε) √ε → π M / √(2 f''(x_*))` | `one_variable` | `MainTheorem.lean` |
| Section II | Samples fixed in advance need at least `ν \|D\| (M/ε)^d − 1` points | `fixed_sample_bound` | `FixedSamples.lean` |
| Section II | `n(T)/T^d → ν` and `ν > 0` | `covering_constant` | `Base.lean` |
| Section II | `ν = 2^{-d}` for the sup norm, `ν = 1/2` for `d = 1` and for the `ℓ_1` norm with `d = 2` | `nu_supNorm`, `nu_dim_one`, `nu_two` | `CoveringConstant.lean` |
| Section III | Lower bound for every valid set of samples | `lower_bound` | `Base.lean` |
| Section IV | The method of steps 1 to 3 as a sequential rule that sees `f` only through past values | `method_run`, `method_guarantee` | `MethodRun.lean` |
| Section IV | Upper bound for the number of samples of the method | `method_count_le` | `CountBound.lean` |

## Files

`lean/CoveringDensity/`

| File | Contents |
|---|---|
| `Norm.lean`, `CoveringConstant.lean` | Norms, values of `ν` |
| `Base.lean` | Covering constant, setting, lower bound |
| `Descent.lean`, `Asymptotics.lean` | Slope bound near the minimizers, limits of the parameters |
| `Sequential.lean`, `Method.lean`, `Parameters.lean` | Sequential methods, cells and the three steps, the parameters of equation (6) |
| `MethodRounds.lean`, `MethodRun.lean` | The method as a sequential rule, its guarantee |
| `CountCells.lean`, `CountLeaves.lean`, `CountTree.lean`, `CountIntegral.lean`, `CountTotal.lean`, `CountParameters.lean`, `CountBound.lean` | Number of samples of the method |
| `Laplace.lean`, `Corollary.lean`, `FixedSamples.lean` | Limit of the integral, Corollary 2, samples fixed in advance |
| `LimitOfCount.lean`, `MainTheorem.lean` | Theorem 1 and Corollary 2 |

The 22 files have 6,295 lines and 344 theorems and lemmas. No file contains `sorry`. The value
`ν = 2/√27` for the Euclidean plane, the planar formula for `ν` and the upper bound for `ν` in high
dimension are quoted from the literature in the paper and are not part of the Lean files.

`numerics/` holds the Rust program that draws Fig. 1 of the paper. It uses the standard library only.

## Build

The Lean project uses Lean 4.32.2 and Mathlib v4.32.2, with the exact dependency revisions in
`lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed, run

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Axioms.lean
```

The first command fetches Mathlib and its compiled files (about 8 GB). The second compiles the files of
this repository and fails on any error or warning, in 70 seconds on 12 threads. The last one prints
the axioms of the main statements, which are `propext`, `Classical.choice` and `Quot.sound`.

The figure is written to `numerics/output/figure1.tex` by

```sh
cd numerics
cargo run --release
```

## AI assistance

The Lean definitions, statements and proofs and the Rust program were written with AI assistance
(Claude Code), and Codex compared the statements with the paper. The Lean kernel checks every proof.

## Licence and citation

The code is under [the MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Citation data are in [CITATION.cff](CITATION.cff).
