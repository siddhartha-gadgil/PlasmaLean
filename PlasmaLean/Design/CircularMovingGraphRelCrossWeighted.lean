/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossTranslation

/-! # Weighted subadditivity for the two one-sided detectors -/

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


namespace Grey


namespace Aperture

variable {D : Set Space} {C H r : ℝ} {v w : Space} {f : Space → ℝ}

theorem almost_subadditive (reg : Cuts.Regular D) (cf : Continuous f)
    (pf : ∀ z, 0 ≤ f z) (out : Bool)
    {a b : Space} (pa : ‖a‖ < 1) (pb : ‖b‖ < 1)
    {e : ℝ} (k : ∀ z ∈ thickening 1 D, f (z+a) ≤ f z + e) :
    (∫ z in edge D out (a+b), f z) ≤
      (∫ z in edge D out a, f z) + (∫ z in edge D out b, f z) +
        volume.real (edge D out b) * e := by
  have j := edge_meas reg.op.measurableSet out
  have d := (reg.bd.thickening (δ:=1)).subset (edge_near (out:=out) pb)
  have m := cover_integral (j a) (measurable (j b) a)
    (nearby_integrable reg.bd cf pa) (shifted_integrable d cf a) pf (subdivide D out a b)
  exact m.trans ((add_le_add_right (translate_edge reg cf pb out k) _).trans_eq
    (add_assoc _ _ _).symm)

/-- Unnormalized one-way energy sampled at displacement h v. -/
def sample (D : Set Space) (f : Space → ℝ) (v : Space) (out : Bool) (h : ℝ) :=
  ∫ z in edge D out (h • v), f z

theorem edge_control (pc : 0 < C) (k : LayerBound D C) (out : Bool)
    {h B : ℝ} (hv : ‖v‖ < B) (ph : 0 ≤ h) (hs : B*h ≤ 1) :
    volume.real (edge D out (h • v)) ≤ C*(B*h) := by
  rcases ph.eq_or_lt with rfl|p
  · cases out <;> simp [edge,shift]
  have t : ‖h • v‖ < B*h := by
    rw [norm_smul,Real.norm_of_nonneg p.le,mul_comm]
    exact mul_lt_mul_of_pos_right hv p
  exact edge_size pc k out ⟨(norm_nonneg _).trans_lt t,hs⟩ t

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
