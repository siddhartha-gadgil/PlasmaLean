/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalTrialBound

/-! # Recover time-dependent tests along a compact subsequence -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
open Flight.Species

/-- Time of evaluation of the comparator may vary in the approximating slices. -/
theorem close_test {h : Species.Phase → ℝ} {B : Weight → ℝ → ℝ} {t : ℝ}
    {a : ℕ → ℝ} {g : ℕ → Species.Phase → ℝ} {u : Species.Phase → ℝ}
    (ih : Integrable h Species.ν)
    (cb : ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) → ContinuousOn (B φ) (Icc 0 10))
    (ht : t ∈ Icc 0 10) (ha : ∀ n, a n ∈ Icc 0 10)
    (ag : ∀ n, Every.Slice h B (a n) (g n))
    (lm : Tendsto a atTop (𝓝 t)) (tend : Stability.Paired Species.ν g u) :
    ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      (∫ x, u x * eval φ t x ∂Species.ν) = B φ t := by
  intro φ τ c
  obtain ⟨M, m⟩ := τ.bound
  have bound (s x) : ‖eval φ s x‖ ≤ |M| := by
    simpa only [Complex.norm_real] using (m s x).trans (le_abs_self M)
  have se := trial_mem τ t
  have l : Tendsto (fun n => ∫ x, g n x * eval φ t x ∂Species.ν) atTop
      (𝓝 (∫ x, u x * eval φ t x ∂Species.ν)) := by
    simpa only [Function.comp_apply, mul_comm] using tend _ se
  have b := (cb φ τ c t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨lm, Eventually.of_forall fun n => ha n⟩)
  have ig (n) : Integrable (g n) Species.ν := ih.mono' (ag _).meas.aestronglyMeasurable
    ((ag _).bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)
  have i (s n) : Integrable (fun x => g n x * eval φ s x) Species.ν :=
    (ig n).mul_bdd (τ.eval_cont s).measurable.aestronglyMeasurable
      (ae_of_all _ (bound s))
  have e : Tendsto (fun n => (∫ x, g n x * eval φ t x ∂Species.ν) - B φ (a n)) atTop (𝓝 0) := by
    simp_rw [← fun n => (ag n).test φ τ c, ← fun n => integral_sub (i t n) (i (a n) n)]
    rw [← integral_zero Phase ℝ (μ:=Species.ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => h x * (|M|+|M|))
      (fun n => ((i t n).sub (i (a n) n)).aestronglyMeasurable)
      (ih.mul_const _) ?_ ?_
    · intro n
      filter_upwards [(ag n).bound] with x j
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg j.1]
      exact mul_le_mul j.2 ((norm_sub_le ..).trans (add_le_add (bound t x) (bound _ x)))
        (norm_nonneg _) (j.1.trans j.2)
    filter_upwards [ae_all_iff.mpr fun n => (ag n).bound] with x j
    simp_rw [← mul_sub]
    have p := ((τ.cont x.2.1).comp (continuous_id.prodMk
      (continuous_const (y:=(x.1, x.2.2))))).continuousAt.tendsto.comp lm
    exact squeeze_zero_norm (fun n => (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg (j n).1).trans_le (j n).2)
        (norm_nonneg _))) (by simpa [eval] using
          (tendsto_const_nhds (x:=h x)).mul (((tendsto_const_nhds (x:=eval φ t x)).sub p).norm))
  exact sub_eq_zero.mp (tendsto_nhds_unique (l.sub b) e)

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
