/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialCooling

/-! # Electron surplus at a loaded pulse in reference and SI units -/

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

/-- The pure magnetic mixing term in the electron count. -/
def bonus (v : Device τ β) (r : ℝ) :=
  ((∫ y, ‖selfField v y‖^2) - (∫ y, ‖smoothField r (selfField v) y‖^2)) / 192

include d

/-- The correction over the nominal electron stock is strictly positive
at every width and is at least the normalized magnetic variance. -/
theorem surplus :
    0 < bonus v (w/Λ) ∧
    Stability.pulseVolume v.v + bonus v (w/Λ) ≤ Width.electrons J x D (w/Λ) := by
  refine ⟨div_pos (sub_pos.mpr (strict_mixing d)) (by norm_num),?_⟩
  rw [decomposition d]
  exact le_add_of_nonneg_right (integral_nonneg (excess_nonneg d))

theorem inventory_floor :
    Λ^3 * Stability.pulseVolume v.v < inventorySize x J ε w Λ D := by
  rw [Width.inventory J x D ε d.width d.length]
  exact mul_lt_mul_of_pos_left
    (lt_of_lt_of_le (lt_add_of_pos_right _ (surplus d).1) (surplus d).2)
    (pow_pos d.length _)

theorem electrons_floor : Stability.pulseVolume v.v < Width.electrons J x D (w/Λ) :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (surplus d).1) (surplus d).2

/-- Physical particle number uses the same preparation before taking any
dynamical limit. The factor is number per cubic metre times size cubed. -/
theorem si_inventory {L F K : ℝ} {hi : Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ}
    (f : Physical d L hi α K) :
    10^20 * (Cuts.SI.light * Λ)^3 * Stability.pulseVolume v.v < Setup.particles f.cells 2 ∧
    10^20 * (Cuts.SI.light * Λ)^3 * (Stability.pulseVolume v.v + bonus v (w/Λ)) ≤
      Setup.particles f.cells 2 := by
  rw [Fast.Charged.particles f,Width.inventory J x D ε d.width d.length]
  have g : 10^20 * (Cuts.SI.light * Λ)^3 = Accounts.unit * Λ^3 := by
    rw [Accounts.unit,mul_pow,mul_assoc]
  rw [g,← mul_assoc Accounts.unit]
  have p := mul_pos Accounts.unit_pos (pow_pos d.length 3)
  exact ⟨mul_lt_mul_of_pos_left (electrons_floor d) p,
    mul_le_mul_of_nonneg_left (surplus d).2 p.le⟩

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
