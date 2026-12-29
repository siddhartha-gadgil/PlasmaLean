/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteControlled

/-! # Protected tori, physical launch and mean field ceilings -/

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
namespace Dilute


/-- The scale is free. The selected record attains the electromagnetic
ceilings by two successive choices of parameters. -/
theorem controlled (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) (M : ℝ) :
    ∃ (d : Device τ b) (ρ : ℝ), M < d.l ∧ 0 < ρ ∧ d.Ideal ∧
      ∀ Bmax : ℝ, 0 < Bmax → Controlled d ρ Bmax := by
  obtain ⟨d,ρ,big,p,w,h⟩ := pulses τ b pt pb M
  exact ⟨d,ρ,big,p,w,fun _ q => Pulses.controlled d q (h _ q)⟩

theorem sheet_floor {τ b : ℝ} (d : Device τ b) :
    ∃ k > (0:ℝ), ∀ {c a ρ H h δ e Bmax η minD z f : ℝ}
      {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ} {draw : ℝ≥0}
      {w : Sample d x y a α draw}, Whole w ρ H h δ e Bmax η minD z f →
      ∀ φ ψ, w.Λ*k ≤ Bmax/2 * |d.firstSheet a w.Λ φ| ∧
        w.Λ*k ≤ Bmax/2 * |d.lastSheet a w.Λ ψ| := by
  obtain ⟨k,p,g⟩ := d.sheet_tradeoff
  refine ⟨k,p,?_⟩
  intro c a ρ H h δ e Bmax η minD z f x y α draw w u
  have l := u.exterior.protected_pulse
  exact g l.scale l.positive l.launch (fun _ => (u.exterior.launch _).1.le)

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
