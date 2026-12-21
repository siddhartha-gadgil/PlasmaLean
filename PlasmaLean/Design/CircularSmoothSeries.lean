/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothMode
public import PlasmaLean.Design.CircularSmoothFit

/-! # Differentiating the Fourier representation and its finite sums -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def raised (a : ℕ → ℂ) (i : ℕ) := nextCoeff (a i) i

def partialWave (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :=
  ∑ i ∈ Finset.range n, harmonicTerm (a (i+1)) (i+1) z

variable {a : ℕ → ℂ} {k : ℕ}

theorem Moment.raised_moment (h : Moment (k+1) a) : Moment k (raised a) := by
  have eq : weight k (raised a) = weight (k+1) a := by
    funext i
    unfold weight raised
    rw [nextCoeff_norm,pow_succ]
    push_cast
    ring
  unfold Moment
  rw [eq]
  exact h

theorem partial_deriv (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (partialWave a n) (partialWave (raised a) n z) z := by
  unfold partialWave raised
  exact HasDerivAt.fun_sum fun i _ => harmonicTerm_deriv (a (i+1)) (i+1) z

theorem series_deriv (h : Moment 1 a) (t : ℝ) :
    HasDerivAt (CircleEquation.series a) (CircleEquation.series (raised a) t) t := by
  let G := fun (b : ℕ → ℂ) (i : ℕ) (x : ℝ) => (b (i+1) * CircleEquation.wave (i+1) x).re
  have step (i : ℕ) (x : ℝ) : HasDerivAt (G a i) (G (raised a) i x) x := by
    simpa [harmonicTerm_real,G,raised] using
      (harmonicTerm_deriv (a (i+1)) (i+1) x).real_of_complex
  apply hasDerivAt_tsum (g := G a) (g' := G (raised a)) h.raised_moment.waves step _
    (h.waves.eval t)
  intro i y
  unfold G
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,wave_norm,mul_one])

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
