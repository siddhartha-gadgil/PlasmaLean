/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumAverage

/-! # Reflection reduction of a helium dipole to a nonpositive integrand -/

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


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

structure Fuel (D T g : Space → ℝ) (j : Space) : Prop where
  dInt : Integrable D
  tInt : Integrable T
  tCont : Continuous T
  gCont : Continuous g
  dOdd : ∀ p, (D p - D (-p))/2 = g p * ⟪p,j⟫
  tEven : ∀ p, T (-p) = T p
  gRad : ∀ p q, ‖p‖ = ‖q‖ → g p = g q
  gPos : ∀ p, 0 ≤ g p
  tPos : ∀ p, 0 ≤ T p
  sample : ∃ p : Space, ‖p‖ = 27000 ∧ ⟪p,j⟫ ≠ 0 ∧ 0 < T p ∧ 0 < g p

def signed (P : Parameters) (D T : Space → ℝ) (j : Space) (f : ℝ → ℝ) :=
  pairDensity (scaledRate P.c P.q * beam f j) D T

def axial (P : Parameters) (g T : Space → ℝ) (j : Space) (f : ℝ → ℝ)
    (z : Space × Space) :=
  scaledRate P.c P.q z * g z.1 * T z.2 * (⟪z.1,j⟫ * beam f j z)

def reduced (P : Parameters) (g T : Space → ℝ) (j : Space) (f : ℝ → ℝ)
    (z : Space × Space) :=
  scaledRate P.c P.q z * g z.1 * T z.2 * paired f j z.1 z.2

variable {D T g : Space → ℝ} {P : Parameters}

theorem Fuel.signed_int (a : Fuel D T g j) (w : Weight f) (P : Parameters) :
    Integrable (signed P D T j f) incidentVolume := by
  obtain ⟨_,h⟩ := w.beam_bound j
  exact ((scaledRate_bound P.hc P.q).test (w.beam_meas j) h).integrable a.dInt a.tInt

theorem Fuel.first (a : Fuel D T g j) (P : Parameters) (f : ℝ → ℝ) (z : Space × Space) :
    axial P g T j f z = (signed P D T j f z + signed P D T j f (invert z))/2 := by
  obtain ⟨p,q⟩ := z
  have r : scaledRate P.c P.q (-p,-q) = scaledRate P.c P.q (p,q) :=
    Mild.Column.Sheet.rate (LinearIsometryEquiv.neg ℝ) P.c P.q (p,q)
  simp only [axial,signed,pairDensity,invert,Pi.mul_apply,r,beam_neg,a.tEven]
  rw [show D (-p) = D p - 2 * (g p * ⟪p,j⟫) by linarith only [a.dOdd p] ]
  ring

theorem Fuel.second (a : Fuel D T g j) (P : Parameters) (f : ℝ → ℝ) (z : Space × Space) :
    reduced P g T j f z = (axial P g T j f z + axial P g T j f (twist z))/2 := by
  obtain ⟨p,q⟩ := z
  have r := Mild.Column.Sheet.rate (turn q) P.c P.q (p,q)
  change scaledRate _ _ (turn q p,turn q q) = _ at r
  rw [turn_fixed] at r
  simp only [reduced,axial,twist,paired,r,a.gRad (turn q p) p ((turn q).norm_map _)]
  ring

theorem Fuel.reduction (a : Fuel D T g j) (w : Weight f) (P : Parameters) :
    Integrable (reduced P g T j f) incidentVolume ∧
    (∫ z, signed P D T j f z ∂incidentVolume) =
      ∫ z, reduced P g T j f z ∂incidentVolume := by
  obtain ⟨h,b⟩ := average invert_volume (a.signed_int w P) (a.first P f)
  obtain ⟨k,c⟩ := average twist_volume h (a.second P f)
  exact ⟨k,b.trans c⟩

theorem Fuel.reduced_nonpos (a : Fuel D T g j) (w : Weight f) (P : Parameters) :
    reduced P g T j f ≤ 0 := by
  rintro ⟨p,q⟩
  change _ * paired f j p q ≤ (0:ℝ)
  by_cases e : accepted P.c (p,q) = 0
  · simp [scaledRate,e]
  have m := mul_nonneg P.hq (accepted_range P.hc (p,q)).1
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg m (a.gPos p)) (a.tPos q)) (w.paired_nonpos e j)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
