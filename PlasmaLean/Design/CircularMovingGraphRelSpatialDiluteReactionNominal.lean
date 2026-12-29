/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteReactionSix

/-! # The ten-second pulse on physical space and unrestricted momentum -/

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

open Rel.Transfer
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace ReactionLaw

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

theorem unit_law (b : Calibrated) (P : Parameters) (u : Cell) (z : Species.Momentum) :
    law 1 b P (fun p => u p) z = rawLaw b P u z := by
  have a : population 1 u = fun p => u p := by
    funext p
    simp [population]
  simpa only [a,inv_one,one_pow,one_mul] using law_eq b P u one_pos z

/-- Direct physical equations for the fixed density case. The kinetic
integrals range over all momentum, including those of both daughters. -/
theorem ten_seconds (p : ∀ i, 0 ≤ α i) :
    let f := fun t x z => Operation.restore r.cells t x z
    Six (Dilation.back (SI.light*Λ) ⁻¹' d.W) 1 d.a.p P f r.system.E r.system.B α ∧
    readings 1 d.a.p P f = r.input.powers := by
  intro f
  have D : distribution 1 r.cells = f := by
    funext t x z
    simp [distribution,population,back,f]
  have U : region 1 (Dilation.back (SI.light*Λ) ⁻¹' d.W) =
      Dilation.back (SI.light*Λ) ⁻¹' d.W := by
    ext x
    simp [region,back]
  have F (v : ℝ → Space → Space) : field 1 v = v := by
    funext t x
    simp [field,back]
  have H (o : SI.Powers) : power 1 o = o := by
    have h (v : ℝ → Space → ℝ) : channel 1 ((1:ℝ)⁻¹^2) v = v := by
      funext t x
      simp [channel,back]
    simp only [power,h]
  have e := six r one_pos p
  have m := readings_eq d.a.p P one_pos r.cells
  rw [D,U,F,F] at e
  rw [D,H] at m
  exact ⟨e,m⟩

end ReactionLaw

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
