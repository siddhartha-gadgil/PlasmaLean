/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityYield

/-! # Two-scale stability of the total event yield -/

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

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open PhaseData

def pulseVolume (v : TraceVacuum l j A₀ B₀ D₀ E₀) :=
  volume.real (core v.R v.z) + 0.9 * volume.real (core v.S v.w \ core v.R v.z)

/-- The unperturbed homogeneous comparison count in reference volume units. -/
def target (v : TraceVacuum l j A₀ B₀ D₀ E₀)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (t : ℝ) :=
  volume.real (core v.R v.z) * x.s.burn t +
    volume.real (core v.S v.w \ core v.R v.z) * (0.9 * y.s.burn t)

/-- Count only the activated D–T events occurring inside the two
pressure regions. This does not credit any events in the exterior. -/
def released (v : TraceVacuum l j A₀ B₀ D₀ E₀) (Λ : ℝ) (b : Calibrated)
    (P : Parameters) (u : ℝ → Space → Cell) (t : ℝ) :=
  (burn b P u (scaledInner v Λ) t + burn b P u (scaledOuter v Λ \ scaledInner v Λ) t) / Λ^3

/-- A bound on the normalized count error at an arbitrary prefix,
with the perturbation and interface contributions separated. -/
def deviation (v : TraceVacuum l j A₀ B₀ D₀ E₀) (A K M δ q : ℝ) :=
  (Real.sqrt (volume.real (core v.R v.z) * (A * (K*δ^2+M*q))) +
    Real.sqrt (volume.real (core v.S v.w \ core v.R v.z) * (A * (K*δ^2+M*q)))) * 10

theorem normalized {V A K M X Y t : ℝ} (pl : 0 < Λ)
    (h : |X - (Λ^3*V)*Y| ≤ Real.sqrt ((Λ^3*V)*(A*(K*Λ^3*tol^2+M*Λ^2)))*t) :
    |X/Λ^3 - V*Y| ≤ Real.sqrt (V*(A*(K*tol^2+M*Λ⁻¹)))*t := by
  have q : 0 < Λ^3 := by positivity
  rw [show X/Λ^3 - V*Y = (X - (Λ^3*V)*Y)/Λ^3 by field_simp,
    abs_div,abs_of_pos q]
  refine (div_le_div_of_nonneg_right h q.le).trans_eq ?_
  have e : (Λ^3*V)*(A*(K*Λ^3*tol^2+M*Λ^2)) =
      (Λ^3)^2*(V*(A*(K*tol^2+M*Λ⁻¹))) := by field_simp
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq q.le]
  field_simp

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
