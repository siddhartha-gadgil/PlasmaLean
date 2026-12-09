# Seventeen Fourier candidates for static force balance

A six-direction stream function attained the maximum score in this search. On the flat periodic box its planar Poisson bracket with its Laplacian vanishes at every real point. The independent Lean replay checks this differential identity as well as the finite score certificate. The search provides an equilibrium benchmark for G-4 and an example of candidate selection inspired by N-46. Toroidal geometry, particle confinement, stability and thermal performance require separate results. [Winning data](best/candidate.lean) · [Real-variable proof](analytic.lean)

## Construction and objective

Take the flat torus with each period equal to (2π) and use units in which μ₀ = 1. Write ψ(x,y) as a sum of a cos(k·(x,y)) over integer wavevectors. The search admits two to six mutually nonparallel directions, coordinate magnitudes at most five, and signed integer amplitudes of magnitude one or two. These are choices made for a compact demonstration. Define the bracket by {f,g} = fₓgᵧ − fᵧgₓ. The finite checker constructs the cosine expansion of twice {ψ,Δψ}. The unordered pair k,l contributes a coefficient C = aₖaₗ(|k|²−|l|²)det(k,l) at k−l and −C at k+l. This follows from differentiating the cosines and applying the product-to-sum formula to sin(k·x)sin(l·x). Frequencies k and −k denote the same cosine. Sum all contributions at each frequency *before* taking absolute values. This avoids penalizing genuine interference. [Exact coefficient checker](context.lean)

Let D be the sum of the absolute merged coefficients. The score is the integer part of 100 times the number of directions divided by 1+D. Negative controls intentionally satisfy the size constraints. Their nonzero residuals reduce their scores. Every candidate includes formal theorems fixing both its residual and its score, in addition to its admissibility proof. The proof for the winning real function differentiates the actual waves, independently of the checker. A generic Lean equivalence between the checker and the trigonometric bracket for arbitrary mixed-shell data remains open.

| Generation | Mutation or crossover | Compiled packages | Zero residual | Highest score |
| --- | --- | ---: | ---: | ---: |
| 0 | Axial, diagonal and oblique pairs, plus an off-shell control | 5 | 4 | 200 |
| 1 | Reflected pairs, signed amplitudes, imported or rescaled axes | 7 | 4 | 400 |
| 2 | Combine the four oblique directions with the axial directions | 5 | 3 | 600 |

The first unequal-axis control had D=12. The naive merger of two oblique shells had D=280. A final six-direction control containing one incorrectly scaled axis had D=912. Crossovers on the squared-radius-25 shell produced two winners, one with every amplitude +1, another with amplitudes (1,2,−1,1,2,−1). The shorter all-positive package won the tie. [All assessments and lineages](archive.jsonl)

## The physical benchmark

The winning frequencies in order are (3,4), (4,3), (3,−4), (4,−3), (0,5), (5,0). Every wave obeys Δψₖ=−25ψₖ. Linearity makes the same relation hold for the sum. The theorem `PeriodicMHD.winner_zero` proves {ψ,Δψ}=0, and `PeriodicMHD.shell_eigen` works on any common integer shell. `PeriodicMHD.feasible_score_bound` proves 600 is the upper bound for all feasible inputs. The score measures directional count and this residual alone.

In the flat three-dimensional model put B=(−tψᵧ,tψₓ,1). Here t is an amplitude parameter. Direct differentiation gives div B=0, curl B=(0,0,tΔψ), and (curl B)×B=−t²Δψ∇ψ. Thus the winning equilibrium has pressure p=p₀+25t²ψ²/2, with the freedom to choose p₀. `PeriodicMHD.shell_pressure` checks the pressure derivative in each horizontal direction. This assembly is an analytic argument in flat coordinates. The full three-dimensional library contract and its realization in a bounded toroidal device have separate requirements.

There is a literature stopping criterion. For real mean-zero two-dimensional Euler flow on a flat torus, any solution with finite Fourier support has support on a single origin-centered circle or a line through the origin. A finite Fourier stream function with zero bracket gives such a stationary velocity. The nonparallel requirement in our search excludes the line case. Increasing the number of generations in the same finite Fourier grammar therefore cannot yield an exact mixed-shell counterexample. Infinite expansions with controlled tails, a changed metric or additional spatial dependence define different mathematical questions. This published necessity theorem is independent of the Lean sufficiency result above. [Elgindi, Hu and Šverák, Theorem 5.1](https://arxiv.org/pdf/1511.02530#page=10)

## Evidence and reproduction

The project evolutionary runner assessed all three generations using the loopback task server. The independent replay loaded Mathlib and audited 59 named declarations, comprising three per candidate and eight companion results. Every declaration used only standard Lean axioms. Six counterfixtures verified rejection of empty, parallel, zero-amplitude, out-of-degree, out-of-amplitude and overlength inputs. From the repository root run `python3 notes/reasoning/2026-12-09-evolve-mhd-modes/replay.py`. The run folder contains the frozen evaluations, selected parent populations, candidate packages and the explicit deterministic mutation generator. [Replay script](replay.py) · [Mutations and crossovers](make_generation.py)
