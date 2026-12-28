/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStockKinetic

/-! # Instantaneous and cumulative readings of arbitrary cell functions -/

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
open scoped ContDiff ENNReal


namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup


open Conduction
variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    {D : Set Space}

/-- This equality applies separately at each prescribed time. The
exceptional set of positions is allowed to depend on the time. -/
theorem read_cell (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (ht : t ∈ Retain.I) (g : Cell → ℝ) :
    (∫ z in D, g (Operation.restore r.cells t z)) = volume.real D * g ((inventory x).cell t) := by
  have eq := ae_restrict_of_ae_restrict_of_subset sub (Gross.Clock.steady_law r p ht)
  rw [← smul_eq_mul,← setIntegral_const]
  exact integral_congr_ae (eq.mono fun _ h => congrArg g h)

/-- Spatial integral first, then elapsed time. -/
def cumulative (u : ℝ → Space → Cell) (g : Cell → ℝ) (D : Set Space) (t : ℝ) :=
  ∫ w in (0:ℝ)..t, ∫ z in D, g (Operation.restore u w z)

theorem read_total (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (ht : t ∈ Retain.I) (g : Cell → ℝ) (f : ℝ → ℝ)
    (h : ∀ w ∈ Retain.I, g ((inventory x).cell w) = f w) :
    cumulative r.cells g D t = volume.real D * ∫ w in (0:ℝ)..t, f w := by
  rw [cumulative,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro w hw
  have ht' : w ∈ Retain.I := ⟨hw.1,hw.2.trans ht.2⟩
  dsimp only
  rw [read_cell r p sub ht',h w ht']

end PhotonCost

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
