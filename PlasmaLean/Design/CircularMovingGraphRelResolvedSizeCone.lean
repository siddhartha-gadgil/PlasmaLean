/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeJacobian

/-! # Volume is controlled by chart area and any enclosing radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Forms Contract
open Conduction.PlanarResponse.Opening.Meridian (cart cart_preserving)

namespace CrossingSize
variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {ρ : ℝ}

theorem area (X : Gross.Angle → Space) :
    Gross.area X = ∫ q in angularCell, ‖Gross.normal X q‖ := by
  rw [Gross.area,Gross.angles,angularCell,Measure.volume_eq_prod,
    ← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem compact : IsCompact square := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

theorem cone_majorant (c : ContDiff ℝ 2 X) (p : 0 ≤ ρ) :
    (∫⁻ z in square, ENNReal.ofReal (ρ * ‖Gross.normal X z.1‖ * z.2^2)) =
      ENNReal.ofReal (ρ * Gross.area X / 3) := by
  have k : Continuous (fun z : Gross.Angle × ℝ => ρ * ‖Gross.normal X z.1‖ * z.2^2) :=
    (continuous_const.mul ((Gross.normal_cont c).norm.comp continuous_fst)).mul
      (continuous_snd.pow 2)
  have i := k.continuousOn.integrableOn_compact (μ:=volume) compact
  have e : (∫ t in Icc (0:ℝ) 1, t^2) = 1/3 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
    norm_num
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => by
      change 0 ≤ _ * _ * _^2
      positivity),square,Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod_mul (fun q => ρ * ‖Gross.normal X q‖) (fun t : ℝ => t^2),e,
    integral_const_mul,← area]
  ring_nf

/-- The chart may have folds, seams and multiplicity. Every bounded set
whose frontier it covers satisfies the same upper bound. -/
theorem volume_radius (k : Bornology.IsBounded A) (m : frontier A ⊆ X '' angularCell)
    (c : ContDiff ℝ 2 X) (p : 0 ≤ ρ) (u : range X ⊆ closedBall U ρ) :
    3 * volume.real A ≤ ρ * Gross.area X := by
  have i := addHaar_image_le_lintegral_abs_det_fderiv volume
    (cart.measurableEmbedding.measurableSet_image' compact.measurableSet)
    (f := cone U X) (fun z _ => (differentiate c U z).1.hasFDerivAt.hasFDerivWithinAt)
  have j := (measure_mono (cone_cover k m U)).trans i
  rw [← cart_preserving.setLIntegral_comp_emb cart.measurableEmbedding,
    ← Measure.volume_eq_prod] at j
  have l : volume A ≤ ENNReal.ofReal (ρ * Gross.area X / 3) := by
    rw [← cone_majorant c p]
    refine j.trans (setLIntegral_mono' compact.measurableSet ?_)
    rintro ⟨q,s⟩ _
    apply ENNReal.ofReal_le_ofReal
    rw [cone_det c U q s,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have a : ‖X q - U‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact u (mem_range_self q)
    have r := (abs_real_inner_le_norm (Gross.normal X q) (X q-U)).trans
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left r (sq_nonneg s)).trans_eq (by dsimp; ring)
  have w := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
  have z : 0 ≤ Gross.area X := integral_nonneg fun _ => norm_nonneg _
  rw [ENNReal.toReal_ofReal (by positivity),← measureReal_def] at w
  linarith only [w]

end CrossingSize

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
