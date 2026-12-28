/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapIntegral

/-! # Variation at fixed material flux for square-integrable fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

theorem measurable (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (z : MemLp Z 2 (volume.restrict D)) (s : ℝ) :
    AEStronglyMeasurable (fun x => form R s x (Z x) (Z x)) (volume.restrict D) ∧
    AEStronglyMeasurable (fun x => rate R s x (Z x) (Z x)) (volume.restrict D) := by
  have f : Continuous (F R s) := (smooth_F c).continuous.comp (continuous_const.prodMk continuous_id)
  have d : Continuous (Fdot R s) :=
    (continuous_Fdot c).comp (continuous_const.prodMk continuous_id)
  have j : Continuous (J R s) := (smooth_J c).continuous.comp (continuous_const.prodMk continuous_id)
  have k : Continuous (Jdot R s) :=
    (continuous_Jdot c).comp (continuous_const.prodMk continuous_id)
  have h := (continuous_id (X:=Space)).aestronglyMeasurable.prodMk z.aestronglyMeasurable
  have a := ((f.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable h
  have b := ((d.comp continuous_fst).clm_apply continuous_snd).comp_aestronglyMeasurable h
  have l := j.aestronglyMeasurable (μ := volume.restrict D)
  have r := k.aestronglyMeasurable (μ := volume.restrict D)
  exact ⟨(a.inner a).div₀ l,
    ((((a.inner b).add (b.inner a)).mul l).sub ((a.inner a).mul r)).div₀ (l.pow 2)⟩

theorem normSq_rate (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (w : Chart W V (R t)) (z : MemLp Z 2 (volume.restrict D)) :
    HasDerivAt (normSq D R Z) (2 * power D Z R 0 0 0 0 t) t := by
  obtain ⟨I,n,k,_,p⟩ := interval (t:=t) cp c fun x _ => positive w x
  obtain ⟨L,_,bound⟩ := upper cp k c p
  have a := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict D)
    (F := fun s x => form R s x (Z x) (Z x)) (F' := fun s x => rate R s x (Z x) (Z x))
    (bound := fun x => L * ‖Z x‖^2) n (Eventually.of_forall fun s => (measurable c z s).1)
    (form_integrable cp md w z z) (measurable c z t).2
    ((ae_restrict_mem md).mono fun x hx s hs => by
      simpa only [sq] using bound s hs x (subset_closure hx) (Z x) (Z x))
    ((square_int z).const_mul L) ((ae_restrict_mem md).mono fun x hx s hs =>
      derivative c (p s hs x (subset_closure hx)) _ _)).2
  have e : (∫ x in D, rate R t x (Z x) (Z x)) = 2 * power D Z R 0 0 0 0 t := by
    rw [power,← integral_const_mul]
    exact setIntegral_congr_fun md fun x _ => rate_diag (positive w x) Z
  rw [← e]
  exact a

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
