/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationJacobian

/-! # Signed volume formula for continuous displacements of one corrected solid -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

theorem signed_smooth (h : RegularMove Ψ) (i : CurvedFace) :
    ContDiff ℝ 2 (signed Ψ i) := by
  have c : ContDiff ℝ 3 (line Ψ i) :=
    (((h.smooth.of_le (by norm_num : (3 : ℕ∞ω) ≤ 15)).comp i.ak.contDiff).comp contDiff_snd).add
      (contDiff_fst.smul (((h.normal_smooth i).of_le (by norm_num)).neg.comp contDiff_snd))
  let D := fun z => (fderiv ℝ (line Ψ i) z).comp cartEquiv.symm.toContinuousLinearMap
  have m : ContDiff ℝ 2 D :=
    (c.fderiv_right (by norm_num : (2:ℕ∞ω)+1 ≤ 3)).clm_comp contDiff_const
  unfold signed
  simp_rw [det_transfer,det_triple]
  exact ((crossBilinear.contDiff.comp (m.clm_apply contDiff_const)).clm_apply
    (m.clm_apply contDiff_const)).inner ℝ (m.clm_apply contDiff_const)

def areaTerm (Ψ : Space ≃ₜ Space) (i : CurvedFace) (F : Space → ℝ) (z : BoxPoint) :=
  |signed Ψ i z| * F (line Ψ i z)

theorem area_cont (h : RegularMove Ψ) (i : CurvedFace) {F : Space → ℝ} (c : Continuous F) :
    Continuous (areaTerm Ψ i F) :=
  (signed_smooth h i).continuous.abs.mul (c.comp (line_smooth h i).continuous)

theorem layer_change (h : RegularMove Ψ) (d : Small b f) (c : Small b g) (F : Space → ℝ) :
    (∫ x in line Ψ i '' layer f g, F x) = ∫ z in layer f g, areaTerm Ψ i F z :=
  cell_change cart_preserves (measurable_layer d.cont c.cont)
    (fun _ _ => (line_smooth h i).differentiable (by norm_num) _) (layer_inj d c) F

theorem difference_eq {S T : Set Space} {F : Space → ℝ}
    (m : MeasurableSet S) (n : MeasurableSet T)
    (u : IntegrableOn F S) (v : IntegrableOn F T) :
    (∫ y in T, F y) - (∫ y in S, F y) =
      (∫ y in T \ S, F y) - (∫ y in S \ T, F y) := by
  have d : T \ S = T \ (S ∩ T) := by ext; simp [and_comm]
  have e : S \ T = S \ (S ∩ T) := by ext; simp
  rw [d,e,setIntegral_sdiff (m.inter n) v inter_subset_right,
    setIntegral_sdiff (m.inter n) u inter_subset_left]
  ring

def shift (P : Set Space) (b : Audit.Custom.Normal Ψ i) (g : Label) (F : Space → ℝ) :=
  (∫ y in body P b g, F y) - (∫ y in P, F y)

theorem compact_int {Q : Set Space} (k : IsCompact (closure Q))
    {F : Space → ℝ} (c : Continuous F) : IntegrableOn F Q :=
  (c.continuousOn.integrableOn_compact k).mono_set subset_closure

theorem signed_change (a : Solid Ψ i P) (k : IsCompact (closure P)) (c : Small b g)
    {F : Space → ℝ} (l : Continuous F) :
    shift P b g F = ∫ p, (∫ r in (0:ℝ)..g p, areaTerm Ψ i F (r,p)) ∂cellMeasure := by
  have e := layers a.reg (small_zero b) c P
  have j := layers a.reg c (small_zero b) P
  rw [body_zero a b] at e j
  rw [shift,difference_eq a.op.measurableSet (body_open a c).measurableSet
    (compact_int k l) (compact_int (body_compact a k b g) l),
    setIntegral_congr_set e,setIntegral_congr_set j,layer_change a.reg (small_zero b) c,
    layer_change a.reg c (small_zero b)]
  exact signed_layer c.cont (area_cont a.reg i l)

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
