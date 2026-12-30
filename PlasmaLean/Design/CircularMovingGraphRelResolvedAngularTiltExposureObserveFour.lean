/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveIntercept

/-! # The affine launch response survives unrestricted neutral and ash rates -/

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

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


theorem hit (d₀ : BalancedPulse b W S w Λ L F hi rate) (R : ℝ)
    (t : ℕ → ℝ) (α : ℕ → Fin 6 → ℝ) (pt : ∀ n, 0 < t n)
    (p : ∀ n i, 0 ≤ α n i) (l : ∀ n, α n 0 ≤ R) (r : ∀ n, α n 2 ≤ R)
    (u : Tendsto t atTop (𝓝 0))
    (h : Tendsto (fun n => α n 1*t n) atTop (𝓝 0))
    (j : Tendsto (fun n => α n 4*t n) atTop (𝓝 0)) (e : 0 < δ) :
    ∃ n, ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
      ‖normalizedElectric d (t n) - affine d₀ (α n 0) (α n 2)‖ ≤ δ := by
  let y := fun n => (t n)⁻¹
  have v : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨u,Eventually.of_forall pt⟩)
  obtain ⟨a,φ,k,w,f⟩ := resting_subsequence d₀ R y α (fun n => inv_pos.mpr (pt n))
    p l r v (by simpa [y] using h)
  have g : (4 : Fin 6) ∉ a.lost := by
    intro m
    have D : Tendsto (fun n => α (φ n) 4*t (φ n)) atTop atTop := by
      simpa [y] using w.diverge 4 m
    exact not_tendsto_atTop_of_tendsto_nhds (j.comp k.tendsto_atTop) D
  have z : a.k 4 = 0 := by
    refine tendsto_nhds_unique ?_ (j.comp k.tendsto_atTop)
    simpa [y,Function.comp_def] using w.finite 4 g
  obtain ⟨n,b⟩ := (f 1 zero_lt_one δ e).exists
  refine ⟨φ n,fun d v => ?_⟩
  have c := b d v
  erw [frozen_affine a d₀ z g zero_lt_one (p (φ n)) v] at c
  simpa [y] using c

def tritiumHelium (α : Fin 6 → ℝ) := max 1 (max (α 1) (α 4))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
