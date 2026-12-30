/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRelative
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticPair

/-! # Contact rates at fixed and sublinearly growing angular diffusion -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

variable {V Δ : ℝ} {H : Set Space}
open Gross.Tree.Kinetic.Joint

namespace Magnetic

variable {m : Mask k} {ℓ ρ : ℝ}

variable {L₀ M₀ t : ℝ} {j : PulseSpecies}


theorem fraction_limit (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (P V M₀ L₀ : ℝ)
    {a : ℝ → ℝ} (q : Tendsto (fun ℓ => a ℓ / ℓ) atTop (𝓝 0)) :
    Tendsto (fun ℓ => fractionBound b k j H P V M₀ L₀ (a ℓ) ℓ) atTop (𝓝 0) := by
  have m : Tendsto (fun ℓ : ℝ => (entryDensity b (position j)).toReal / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have g : Tendsto (fun ℓ : ℝ => drift x k (position j) P V L₀ / ℓ^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  let e := 3 * M₀ * L₀ / Gross.initial H j
  have u := ((m.add (q.mul_const (diffusion x k (position j) L₀))).add g).const_mul e
  rw [zero_mul,zero_add,zero_add,mul_zero] at u
  apply u.congr
  intro ℓ
  unfold fractionBound
  dsimp [e]
  ring

theorem fraction_fixed (b : Family J x (Spatial.chargeUnit ε) M 10) (k : Collar B)
    (j : PulseSpecies) (H : Set Space) (P V M₀ L₀ t : ℝ) :
    Tendsto (fun Λ => fractionBound b k j H P V M₀ L₀ t (SI.light*Λ)) atTop (𝓝 0) :=
  (fraction_limit b k j H P V M₀ L₀ (a:=fun _ => t)
    (tendsto_const_nhds.div_atTop tendsto_id)).comp (tendsto_id.const_mul_atTop light_pos)

theorem eventually_window (p : 0 < L₀)
    (z : P / |Collar.coupling i| * k.A ≤ L₀) :
    ∀ᶠ Λ in atTop, Window k i (SI.light*Λ) P (L₀/(SI.light*Λ)) ∧
      3 * (L₀/(SI.light*Λ)) ≤ 1/2 := by
  have j : Tendsto (fun Λ : ℝ => L₀/(SI.light*Λ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop light_pos)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    j.eventually (gt_mem_nhds (div_pos k.positive (by norm_num : (0:ℝ) < 10))),
    j.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with Λ u b f
  exact ⟨scale_window (mul_pos light_pos u) p z (by linarith only [b]),by linarith only [f]⟩

end Magnetic

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
