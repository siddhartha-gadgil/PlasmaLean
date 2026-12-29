/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSlice

/-! # Uniform edge volume on a source face -/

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

open Conduction Conduction.PlanarResponse Conduction.PlanarResponse.Opening
open Fields.QSRank CoilControl
open scoped Topology
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace}

local instance : IsFiniteMeasure angles := by unfold angles; infer_instance
local instance (R : ℝ) : IsFiniteMeasure (volume.restrict (normalBox R)) := by
  rw [normalBox_measure]
  infer_instance

variable {R H δ Λ e b B : ℝ}


theorem small_edge (a : PhysicalFace Ψ j)
    (h : RegularCuts (fun q => movedPoint Ψ j q 1) H)
    (p : 0 ≤ R) (pd : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ Λ : ℝ in atTop, ∀ b : ℝ, |b| ≤ H →
      volume.real (sheetBand Ψ j Λ R ∩ edge Λ b e) ≤ Λ^2 * δ := by
  have k : IsCompact (Icc (-1:ℝ) 1 ×ˢ angularCell) := isCompact_Icc.prod angularBox_compact
  obtain ⟨B,bB⟩ := k.exists_bound_of_continuousOn a.jac_cont.continuousOn
  have pb : 0 < |B|+1 := by positivity
  have bd : tubeBound Ψ j (|B|+1) := fun z hz =>
    (bB z hz).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have c : Continuous (fun q => movedPoint Ψ j q 1) := by
    have := a.point
    fun_prop
  obtain ⟨e,pe,t⟩ := small_intervals (c.comp continuous_snd).measurable
    (isCompact_Icc (a:=-H) (b:=H)) (fun b hb => h.null (abs_le.mpr hb) c R) (div_pos pd pb)
  refine ⟨e/2,half_pos pe,?_⟩
  filter_upwards [a.coarea p,eventually_gt_atTop (0:ℝ),eventually_ge_atTop R,
    eventually_ge_atTop (R/(e/2))] with Λ eq pl l u b hb
  have v := eq ((edge Λ b (e/2)).indicator (fun _ => (1:ℝ)))
  rw [setIntegral_indicator (edge_meas ..),setIntegral_const,smul_eq_mul,mul_one] at v
  rw [v]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have w : R/Λ ≤ e/2 := by rw [div_le_iff₀ pl,mul_comm]; exact (div_le_iff₀ (half_pos pe)).mp u
  refine (slice_integral a bd pb.le pl l w b).trans ?_
  unfold sliceZone
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ((lt_div_iff₀ pb).mp (t b (abs_le.mp hb))).le

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
