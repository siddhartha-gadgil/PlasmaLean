/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxReading

/-! # Arbitrarily narrow fixed relative widths with simultaneous readings -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

variable {τ b c ε : ℝ} (d : Device τ b)
    (x : Zone d.a c 1) (y : Zone d.a c 0.9) (P : Parameters)
    (P₀ R N Q : ℝ) {V₀ E₀ δ : ℝ}

open Conduction

theorem readings (cal : CollarEnergy.Reference d x y ε P P₀ R N Q)
    (he : 0 < ε) (pm : 0 ≤ P.A+10*N) :
    ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H,
    ∀ B : ℝ, 0 ≤ B → ∀ ξ : ℝ, 0 < ξ →
    ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧ ∀ᶠ Λ : ℝ in atTop,
    ∀ {L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}, (∀ i, A i ≤ α i) →
    ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ,
    ∀ f, Detector h f → Band h B Λ f → Reading r h ξ f := by
  obtain ⟨h,u,q⟩ := Relaxation.amperes d x y P P₀ R N Q cal he pm
  obtain ⟨w,p,k⟩ := Conduction.meridian d.wall
  refine ⟨min h w,lt_min u p,?_⟩
  intro z hz B b ξ g
  obtain ⟨A,y,v⟩ := q B b ξ g
  refine ⟨A,y,?_⟩
  filter_upwards [v,k] with Λ l r L C s α f m a j e
  exact read m j he (ready_smaller r (le_min_iff.mp hz.2).2)
    (l f m a (e.enlarge (le_min_iff.mp hz.2).1))

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
