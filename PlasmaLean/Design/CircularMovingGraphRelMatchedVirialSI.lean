/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialRelative

/-! # Electron surplus in physical units for every realizing pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open Kernel Resolved Resolved.WallPhysical
open Resolved.WallPhysical.Fast
open Mild.Pulse.Spatial

variable {c ε w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x (chargeUnit ε) M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

variable {L F K : ℝ} {hi : Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ}

/-- At every preparation the SI electron number strictly exceeds the
nominal count by a displayed fractional premium for the cooled layer.
In SI variables the ratio of thickness to radius is w / (Λ * b.R). -/
theorem actual {d : Loaded b W D w Λ} (f : Physical d L hi α K) :
    10^20 * (Cuts.SI.light * Λ)^3 * Stability.pulseVolume v.v *
      (1 + w / (8*w + 1050*(Λ*b.R))) < Setup.particles f.cells 2 := by
  have r := (lt_div_iff₀ (pulse_pos v)).mp (relative d)
  have l := d.length
  have e : (w/Λ) / (8 * (w/Λ) + 1050*b.R) = w / (8*w + 1050*(Λ*b.R)) := by
    have m : 8 * (w/Λ) + 1050*b.R = (8*w + 1050*(Λ*b.R)) / Λ := by field_simp
    rw [m,div_div_div_cancel_right₀ l.ne']
  rw [e,mul_comm] at r
  have p := mul_pos Accounts.unit_pos (pow_pos d.length 3)
  have g : 10^20 * (Cuts.SI.light * Λ)^3 = Accounts.unit * Λ^3 := by
    rw [Accounts.unit,mul_pow,mul_assoc]
  rw [Fast.Charged.particles f,Width.inventory J x D ε d.width d.length,g,
    ← mul_assoc Accounts.unit, mul_assoc (Accounts.unit * Λ^3)]
  exact mul_lt_mul_of_pos_left r p

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
