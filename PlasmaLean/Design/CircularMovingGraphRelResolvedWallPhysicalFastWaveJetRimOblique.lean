/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimMargin

/-! # A positive signed plane test allowing a transverse current -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
open Plane
variable {κ : Space → ℝ} {A P Q j : Space → Space} {h g : ℝ → ℝ}
    {D a C η : ℝ} {F : Space}

/-- The same separating test works for a rotated current component if the
normal component vanishes on the exposed cap. -/
theorem oblique {f : Space → ℝ}
    (cj : ContDiff ℝ 1 j) (kj : HasCompactSupport j) (dj : ∀ z, fieldDiv j z = 0)
    (s : ∀ x, 0 ≤ level e D x → ContDiffAt ℝ 1 A x) (ka : HasCompactSupport A)
    (p : ∀ x, 0 ≤ level e D x → 0 ≤ ⟪A x,e⟫)
    (q : ∀ᵐ x ∂volume, 0 ≤ level e D x → 0 ≤ fieldDiv A x + ⟪F,j x⟫ + f x)
    (k : Continuous κ) (m : ∃ x, 0 < level e D x ∧ 0 < κ x)
    (g : ∀ x, 0 < level e D x → 0 < κ x → 0 < ⟪A x,e⟫)
    (u : F = e ∨ ∀ x, 0 ≤ level e D x → ⟪e,j x⟫ = 0)
    (i : Integrable (fun x => Plane.bump (level e D x) * f x)) :
    0 < ∫ x, Plane.bump (level e D x) * f x := by
  rcases u with rfl|z
  · exact Spectrum.positive cj kj dj s ka p q k m g i
  let B := fun x => level F 0 x • j x
  have c : ContDiff ℝ 1 B := (level_smooth F 0).smul cj
  have r : HasCompactSupport B := kj.smul_left (f:=level F 0)
  have u (x : Space) (l : 0 ≤ level e D x) : ⟪A x + B x,e⟫ = ⟪A x,e⟫ := by
    rw [inner_add_left,real_inner_comm e (B x)]
    simp [B,real_inner_smul_right,z x l]
  refine Spectrum.positive (A:=fun x => A x + B x) (e:=e) (D:=D) cj kj dj
    (fun x l => (s x l).add c.contDiffAt) (ka.add r)
    (fun x l => (p x l).trans_eq (u x l).symm) ?_ k m
    (fun x l a => (g x l a).trans_eq (u x l.le).symm) i
  filter_upwards [q] with x h
  intro l
  have a : fieldDiv B x = ⟪F,j x⟫ := by
    unfold B
    rw [fieldDiv_smul (level_deriv F 0 x).differentiableAt
      (cj.differentiable one_ne_zero x),dj,mul_zero,add_zero,QSRank.along,(level_deriv F 0 x).fderiv]
    rfl
  rw [div_sum ((s x l).differentiableAt one_ne_zero) (c.differentiable one_ne_zero x),
    a,z x l,add_zero]
  exact h l

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
