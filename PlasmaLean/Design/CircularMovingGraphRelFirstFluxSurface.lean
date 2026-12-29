/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxCone

/-! # The signed scalar Gauss identity for a pressure surface -/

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

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

/-- The normal used by the torus charts is inward. The minus sign in
Gauss' identity produces the conventional outward transfer. -/
structure Surface (D : Set Space) where
  regular : Cuts.Regular D
  F : Plane → Space
  n : Plane → Space
  jac : Plane → ℝ
  cf : Continuous F
  cn : Continuous n
  unit : ∀ q, ‖n q‖ = 1
  ij : Integrable jac cellMeasure
  positive : ∀ q, 0 < jac q
  side : ∀ q v, 0 < ⟪n q,v⟫ →
    (∀ᶠ z in Prompt.cone v, F q + z.1 • z.2 ∈ D) ∧
    ∀ᶠ z in Prompt.cone (-v), F q + z.1 • z.2 ∉ closure D
  gauss : ∀ (g : Space → ℝ), ContDiff ℝ 1 g → ∀ v,
    (∫ x in D, fderiv ℝ g x v) = -(∫ q, jac q * (⟪n q,v⟫ * g (F q)) ∂cellMeasure)

namespace Surface

variable (b : Surface D)

def area := ∫ q, b.jac q ∂cellMeasure

def loss (v : Space) := ∫ q, b.jac q * outward (b.n q) v ∂cellMeasure

def sample (g : Space → ℝ) (u : ℝ) (v : Space) (q : Plane) :=
  b.jac q * (⟪b.n q,v⟫ * g (b.F q + u • v))

theorem loss_int (v : Space) :
    Integrable (fun q => b.jac q * outward (b.n q) v) cellMeasure := by
  refine b.ij.mul_bdd (c:=‖v‖) ?_ ?_
  · unfold outward
    exact ((b.cn.inner (𝕜:=ℝ) continuous_const).max continuous_const).aestronglyMeasurable
  exact ae_of_all _ fun q => (Real.norm_of_nonneg
    (show 0 ≤ outward (b.n q) v from le_max_right _ _)).trans_le (outward_le (b.unit q) v)

theorem sample_bound {g : Space → ℝ} (r : ∀ x, g x ∈ Icc (0:ℝ) 1) (u : ℝ) (v : Space) (q : Plane) :
    ‖b.sample g u v q‖ ≤ b.jac q * ‖v‖ := by
  have h := r (b.F q + u • v)
  rw [sample,norm_mul,Real.norm_of_nonneg (b.positive q).le,norm_mul,Real.norm_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) h.2).trans
    ((norm_inner_le_norm _ _).trans_eq (by rw [b.unit,one_mul]))) (b.positive q).le

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
