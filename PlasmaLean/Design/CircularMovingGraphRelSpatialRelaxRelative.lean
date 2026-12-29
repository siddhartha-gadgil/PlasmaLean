/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxMeasured

/-! # Positive winding current and an arbitrary relative detector target -/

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

open Conduction
open Fields.QSRank
variable {τ b : ℝ} (d : Device τ b)

/-- A positive outside pressure jump suffices to make the winding
normalization nonzero. No lower bound on shell field is needed. -/
theorem linked_ne : linked d.v d.H pulsePermeability ≠ 0 := by
  have a := d.wall.pressure
  obtain ⟨u,h⟩ := incident_lower a d.outer
  have j := a.2.2.2.2 u
  have p := pulsePermeability_pos
  have l : (d.l*‖d.F u‖)^2 =
      (d.l*‖d.D u‖)^2 + 2*pulsePermeability*461426.870592 := by
    rw [mul_pow,mul_pow]
    have l := a.1
    field_simp at j
    linarith
  have q : 0 < d.l * ‖d.F u‖ := by
    have k := mul_nonneg a.1.le (norm_nonneg (d.F u))
    nlinarith [sq_nonneg (d.l*‖d.D u‖)]
  have n := (mul_pos (abs_pos.mpr (surface_axial d.v.dom.outer u)) q).trans_le h
  exact div_ne_zero (fun e => (abs_pos.mp n) (by rw [e, zero_div])) p.ne'

def perScale (ε : ℝ) :=
  SI.light / magneticUnit ε * |linked d.v d.H pulsePermeability|

theorem perScale_pos {ε : ℝ} (he : 0 < ε) : 0 < perScale d ε :=
  mul_pos (div_pos light_pos (magnetic_positive he)) (abs_pos.mpr (linked_ne d))


theorem perScale_eq {ε Λ : ℝ} (he : 0 < ε) (pl : 0 < Λ) :
    perScale d ε * Λ = |linkedSI d ε Λ| := by
  rw [linkedSI, abs_mul, abs_of_pos (div_pos (mul_pos light_pos pl) (magnetic_positive he)),
    perScale]
  ring

section
variable {d}
variable {c ε : ℝ}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ}


theorem Reading.relative {h δ : ℝ} {f : ℝ → ℝ}
    (k : Reading r h (δ * perScale d ε) f) (he : 0 < ε)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    |currentSI r (cut f) t| < δ * |linkedSI d ε Λ| := by
  rw [← perScale_eq d he k.ready.1, ← mul_assoc]
  exact k.physical t ht

end

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
