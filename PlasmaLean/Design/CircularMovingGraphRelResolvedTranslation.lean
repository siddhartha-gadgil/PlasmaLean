/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSeed
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceDifferences

/-! # Translated mollified fractions and pressures are asymptotically constant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mollifier Mollifier.Residual
variable {w Λ : ℕ → ℝ} {b : ℕ → Space} {M y : ℝ}

theorem translate {f : ℕ → Space → ℝ}
    (large : Tendsto w atTop atTop)
    (diff : ∀ n x, ‖x‖ ≤ w n → ‖f n (b n+x)-f n (b n)‖ ≤ kernelL1/w n * ‖x‖ * M)
    (h : Tendsto (fun n => f n (b n)) atTop (𝓝 y)) (x : Space) :
    Tendsto (fun n => f n (b n+x)) atTop (𝓝 y) := by
  have t : Tendsto (fun n => kernelL1/w n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop large
  have z := (t.mul_const ‖x‖).mul_const M
  rw [zero_mul,zero_mul] at z
  have j := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((large.eventually (eventually_ge_atTop ‖x‖)).mono fun n hn => diff n x hn) z)
  simpa [Pi.add_apply] using j.add h

theorem fraction_translate {O : ℕ → Set Space}
    (pw : ∀ n, 0 < w n) (large : Tendsto w atTop atTop)
    (m : ∀ n, MeasurableSet (O n))
    (h : Tendsto (fun n => fraction (w n) (O n) (b n)) atTop (𝓝 y)) (x : Space) :
    Tendsto (fun n => fraction (w n) (O n) (b n+x)) atTop (𝓝 y) := by
  refine translate (M:=1) large ?_ h x
  intro n z t
  have g : ‖b n + z - b n‖ ≤ w n := by simpa
  simpa using fraction_delta (m n) (pw n) g

theorem scalar_translate {f : ℕ → Space → ℝ}
    (pw : ∀ n, 0 < w n) (large : Tendsto w atTop atTop)
    (ext : ∀ n, Extension M (f n))
    (h : Tendsto (fun n => scalar (w n) (f n) (b n)) atTop (𝓝 y)) (x : Space) :
    Tendsto (fun n => scalar (w n) (f n) (b n+x)) atTop (𝓝 y) := by
  refine translate (M:=M) large ?_ h x
  intro n z t
  have g : ‖b n + z - b n‖ ≤ w n := by simpa
  have i (a : Space) : Integrable (fun y => Mollifier.density (w n) (a-y) • f n y) volume := by
    simpa only [smul_eq_mul,mul_comm] using (ext n).integrable (pw n) a
  rw [scalar_mean,scalar_mean]
  have k (q : Space) : ‖f n q‖ ≤ M := by
    have u := (ext n).range q
    rw [Real.norm_of_nonneg u.1]
    exact u.2
  simpa using mean_delta (pw n) g (i _) (i _) (fun y _ => k y)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
