/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialNetScenarios

/-! # Microscopic two-way transport through a parametrized angular cell -/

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


namespace Gross

abbrev Angle := ℝ × ℝ
abbrev Sample := Angle × ℝ × Space

/-- Exactly one fundamental cell, with no duplicated seam. -/
def angles : Set Angle := Ioc (0:ℝ) (2*Real.pi) ×ˢ Ioc (0:ℝ) (2*Real.pi)

/-- Oriented area vector. Its magnitude already includes the Jacobian. -/
def normal (X : Angle → Space) (q : Angle) :=
  cross (fderiv ℝ X q (1,0)) (fderiv ℝ X q (0,1))

variable {X : Angle → Space}

theorem normal_cont (c : ContDiff ℝ 2 X) : Continuous (normal X) := by
  have d := c.continuous_fderiv (by norm_num)
  exact continuous_cross.comp ((d.clm_apply continuous_const).prodMk (d.clm_apply continuous_const))

theorem normal_scale (D : ℝ) (q : Angle) : normal (D • X) q = D^2 • normal X q := by
  simp only [normal,fderiv_const_smul_field]
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem normal_size (X : Angle → Space) (q : Angle) : ‖normal X q‖ = faceJac X q := by
  have eq (u v : Space) : ⟪cross u v, cross u v⟫ = ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫ ^ 2 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    have ee : (cross u v).ofLp =
        ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0] := rfl
    simp only [ee]
    simp
    ring
  simp only [normal,faceJac]
  rw [← eq,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem normal_ne {R z : ℝ → ℝ → ℝ} (e : EmbeddedTorus R z) (q : Angle) :
    normal (torusMap R z) q ≠ 0 := by
  rw [← norm_pos_iff,normal_size]
  exact Real.sqrt_pos.mpr (surface_gram_pos (e.immersion q))

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
