/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCone

/-! # Lower semicontinuity of a localized relative kinetic energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability

variable {X : Type} [MeasurableSpace X] {σ : Measure X} {f : ℕ → X → ℝ} {g h : X → ℝ}

/-- Weak star convergence persists on every measurable subregion. -/
theorem restrict {D : Set X} (wk : Pulse.Discrepancy.Weak σ f g) (m : MeasurableSet D) :
    Pulse.Discrepancy.Weak (σ.restrict D) f g := by
  intro w i
  have a (v : X → ℝ) : (∫ x, D.indicator w x * v x ∂σ) = ∫ x in D, w x * v x ∂σ := by
    rw [← integral_indicator m]
    apply integral_congr_ae
    filter_upwards with x
    by_cases e : x ∈ D <;> simp [e]
  simpa only [a] using wk _ ((integrable_indicator_iff m).mpr i)

/-- Pair with the limiting error itself, using Tau Ceti's square
Cauchy inequality before taking the limit. -/
theorem weak_square [IsFiniteMeasure σ] (wk : Pulse.Discrepancy.Weak σ f g)
    (seq : ∀ n, MemLp (f n) 2 σ) (mg : MemLp g 2 σ) (mh : MemLp h 2 σ)
    {Z : ℕ → ℝ} {B : ℝ} (lim : Tendsto Z atTop (𝓝 B)) (nn : 0 ≤ B)
    (est : ∀ᶠ n in atTop, (∫ z, (f n z-h z)^2 ∂σ) ≤ Z n) :
    (∫ z, (g z-h z)^2 ∂σ) ≤ B := by
  let y := g-h
  have my : MemLp y 2 σ := mg.sub mh
  have conv : Tendsto (fun n => ∫ z, y z * (f n z-h z) ∂σ) atTop
      (𝓝 (∫ z, (g z-h z)^2 ∂σ)) := by
    have a (w : X → ℝ) (m : MemLp w 2 σ) :
        (∫ z, y z * (w z-h z) ∂σ) = (∫ z, y z*w z ∂σ) - (∫ z, y z*h z ∂σ) := by
      simp only [mul_sub]
      exact integral_sub (my.integrable_mul m) (my.integrable_mul mh)
    have e : (∫ z, (g z-h z)^2 ∂σ) = ∫ z, y z * (g z-h z) ∂σ := by
      simp only [y,Pi.sub_apply,pow_two]
    rw [e,a g mg]
    simp_rw [fun n => a (f n) (seq n)]
    exact (wk _ (my.integrable (by norm_num))).sub_const _
  have p : 0 ≤ ∫ z, (g z-h z)^2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have v := le_of_tendsto_of_tendsto (conv.pow 2)
    (lim.const_mul (∫ z, (g z-h z)^2 ∂σ)) (est.mono fun n bound =>
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq my ((seq n).sub mh)).trans
        (mul_le_mul_of_nonneg_left bound p))
  nlinarith

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
