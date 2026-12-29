/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteSquare

/-! # Bounding the full field by the launch and the disturbance -/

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

variable {W : Set Space} {B : ℝ} {Y X : Space → Space}

theorem from_difference (m : Measurable X) (h : ∀ z, ‖X z‖ < B/2)
    (fin : volume W < ⊤)
    (u : AverageSquare W (volume.real W) ((B/2)^2) (Y-X)) :
    AverageSquare W (volume.real W) (B^2) Y := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr fin.ne
  have i : MemLp X 2 (volume.restrict W) :=
    MemLp.of_bound m.aestronglyMeasurable _ (ae_of_all _ fun x => (h x).le)
  have j : MemLp Y 2 (volume.restrict W) := by simpa using u.integrable.add i
  have l {v : Space → Space} (h : MemLp v 2 (volume.restrict W)) :
      Integrable (fun z => ‖v z‖^2) (volume.restrict W) := h.norm.integrable_sq
  have q : (∫ z in W, ‖Y z‖^2) ≤
      ∫ z in W, 2 * ‖(Y-X) z‖^2 + 2*(B/2)^2 := by
    refine integral_mono (l j) (((l u.integrable).const_mul 2).add (integrable_const _)) ?_
    intro z
    have d := norm_add_le (Y z-X z) (X z)
    rw [sub_add_cancel] at d
    have e : ‖Y z‖ ≤ ‖(Y-X) z‖ + B/2 := d.trans (add_le_add le_rfl (h z).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) e 2).trans (by
      nlinarith only [sq_nonneg (‖(Y-X) z‖-B/2)])
  refine ⟨j,q.trans_lt ?_⟩
  rw [integral_add ((l u.integrable).const_mul 2) (integrable_const _),
    integral_const_mul,setIntegral_const,smul_eq_mul]
  linarith only [u.lt]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
