/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupActual

/-! # Closure of essential error intervals under scalar weak convergence -/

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

variable {X : Type} [MeasurableSpace X] {σ : Measure X} {f h : ℕ → X → ℝ} {g u : X → ℝ}

theorem Paired.essential [IsFiniteMeasure σ] (wk : Paired σ f g)
    (seq : ∀ n, MemLp (f n) 2 σ) (mg : MemLp g 2 σ) {B : ℝ}
    (est : ∀ᶠ n in atTop, ∀ᵐ z ∂σ, |f n z| ≤ B) :
    ∀ᵐ z ∂σ, |g z| ≤ B := by
  have i (n) : Integrable (f n) σ := (seq n).integrable (by norm_num)
  have j : Integrable g σ := mg.integrable (by norm_num)
  have a (D : Set X) (m : MeasurableSet D) :
      Tendsto (fun n => ∫ z in D, f n z ∂σ) atTop (𝓝 (∫ z in D, g z ∂σ)) := by
    have l := wk.restrict m (fun _ => (1:ℝ)) (memLp_const _)
    simpa only [one_mul] using l
  have up : g ≤ᵐ[σ] (fun _ => B) := by
    apply ae_le_of_forall_setIntegral_le j (integrable_const _)
    intro D m _
    refine le_of_tendsto (a D m) ?_
    filter_upwards [est] with n d
    exact integral_mono_ae (i n).integrableOn (integrable_const _)
      (ae_restrict_of_ae (d.mono fun _ h => (abs_le.mp h).2))
  have low : (fun _ => -B) ≤ᵐ[σ] g := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) j
    intro D m _
    refine ge_of_tendsto (a D m) ?_
    filter_upwards [est] with n d
    exact integral_mono_ae (integrable_const _) (i n).integrableOn
      (ae_restrict_of_ae (d.mono fun _ h => (abs_le.mp h).1))
  filter_upwards [up,low] with z i j
  exact abs_le.mpr ⟨j,i⟩

theorem Paired.close [IsFiniteMeasure σ] (wk : Paired σ f g)
    (seq : ∀ n, MemLp (f n) 2 σ) (mg : MemLp g 2 σ) (mu : MemLp u 2 σ) {B : ℝ}
    (est : ∀ᶠ n in atTop, ∀ᵐ z ∂σ, |f n z-u z| ≤ B) :
    ∀ᵐ z ∂σ, |g z-u z| ≤ B := by
  have w : Paired σ (fun _ => u) u := fun _ _ => tendsto_const_nhds
  exact (wk.sub w seq (fun _ => mu) mg mu).essential (fun n => (seq n).sub mu) (mg.sub mu) est

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
