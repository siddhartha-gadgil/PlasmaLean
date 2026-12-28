/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedDevice

/-! # Actual launch and pulse witnesses for the measured existence theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)


open Conduction Conduction.PlanarResponse.Opening

/-- Realizations at one scale. The initial datum, winding, marked
measurement plan, allowed changes and phase bounds precede the perturbed
pulse. The draw, survey and plant are chosen after the solution.
The same current is observed as a limit in space and a time derivative.
The four error goals are supplied in their respective physical units. -/
def Witnesses (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε θ width ξ γ : ℝ) (α : Fin 6 → ℝ)
    (Λ minD e b' z f η σ : ℝ) : Prop :=
  0 < Λ ∧ minD < SI.light*Λ ∧
  ∃ (P : Parameters) (P₀ R N Q L C : ℝ) (s : Sensors) (B : Set Space)
    (lo hi E₀ B₀ Z F : ℝ), P.c = c ∧ P.q = 0.01 ∧ Q < L ∧
    E₀ / (SI.light*Λ) < e ∧ B₀ / (SI.light*Λ) < b' ∧
    Z / (SI.light*Λ) < z ∧ F / (SI.light*Λ) < f ∧
  ∃ plan : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
    d.markedCuts Λ plan.E plan.U ∧
  ∃ (B' : Set Space) (l u : ℝ), Nonempty (Stability.Survey d.v d.W B' l u Λ) ∧
  ∃ w u₀, Initialized d.v d.H x y (chargeUnit ε) 1 P.A P₀ R Λ w u₀ ∧
    Stability.CollarLaunch d.v x y (chargeUnit ε) Λ 0 w w ∧
    (∀ a ∈ Ioc (0:ℝ) σ, ∃ w' : Total, w' ≠ w ∧
      Stability.CollarLaunch d.v x y (chargeUnit ε) Λ a w w') ∧
    ∀ {a : ℝ} {w' : Total}, a ∈ Icc (0:ℝ) σ →
      Stability.CollarLaunch d.v x y (chargeUnit ε) Λ a w w' →
    ∃ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ a,
      (∀ n, (r.run.run n).w = w') ∧
      d.Marked plan E₀ B₀ Z F r ∧ AllReadings r width ξ γ ∧
      Conduction.Sections.PointReadings r ξ γ ∧
      Stability.SurveyLog r B' l u θ d.sharp ∧
      (∀ t ∈ Icc (0:ℝ) 10,
        |Stability.released d.v Λ d.a.p P r.cells t - Stability.target d.v x y t| < η) ∧
      Stability.Absorbed Λ r.cells (Stability.released d.v Λ d.a.p P r.cells 10)

end Device


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
