/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorGlue

/-! # Initial velocities that force material displacement and density change -/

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

namespace Evolution

open Material WallVacuum

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

theorem kinetic_pos (c : Regular P) (cp : IsCompact (closure D)) (op : IsOpen D)
    (pm : 0 < μ) (pr : 0 < ρ) (hx : x ∈ D) (w : Material.velocity P t x ≠ 0) :
    0 < kinetic D P μ ρ t := by
  have f : Continuous (Material.velocity P t) :=
    (smooth_velocity c).continuous.comp (continuous_const.prodMk continuous_id)
  have g : Continuous (fun y => μ*ρ*‖Material.velocity P t y‖^2) :=
    continuous_const.mul (f.norm.pow 2)
  have a : 0 ≤ (fun y => μ*ρ*‖Material.velocity P t y‖^2) :=
    fun _ => mul_nonneg (mul_pos pm pr).le (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg a (kinetic_integrable cp c μ ρ t)).mpr
  rw [Measure.restrict_apply g.isOpen_support.measurableSet]
  exact (g.isOpen_support.inter op).measure_pos volume
    ⟨x,(mul_pos (mul_pos pm pr) (pow_pos (norm_pos_iff.mpr w) 2)).ne',hx⟩

/-- Every nonzero initial velocity yields a linear lower bound for the
actual displacement for all sufficiently short nonzero times. -/
theorem moves (c : Regular P) (e : P 0 = Homeomorph.refl _)
    (w : Material.velocity P 0 x ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| * (‖Material.velocity P 0 x‖ / 2) < ‖P t x - x‖ := by
  have h := (rate_R c 0 x).tendsto_slope.norm.eventually
    (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr w)))
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
  simp only [slope_def_module,e,Homeomorph.refl_apply,id_eq,sub_zero,norm_smul,norm_inv,
    Real.norm_eq_abs] at ht
  exact (lt_inv_mul_iff₀ (abs_pos.mpr (mem_compl_singleton_iff.mp ht'))).mp ht

theorem jac_launch (c : Regular P) (e : P 0 = Homeomorph.refl _) (x : Space) :
    HasDerivAt (fun t => J P t x) (fieldDiv (Material.velocity P 0) x) 0 := by
  have j : J P 0 x = 1 := by simp [J,F,e,Homeomorph.refl,ContinuousLinearMap.det]
  have a := rate_J c 0 x
  rw [Jdot_div c (j.symm ▸ one_pos),j,one_mul] at a
  simpa [spatialVelocity,e,Homeomorph.refl] using a

/-- A compressive or expansive initial velocity prevents the motion
from being a volume-preserving relabeling of a stationary plasma. -/
theorem density_changes (c : Regular P) (e : P 0 = Homeomorph.refl _)
    (w : fieldDiv (Material.velocity P 0) x ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), density (P t) (P t x) ≠ 1 := by
  filter_upwards [(jac_launch c e x).eventually_ne (c := 1) w] with t ht
  rw [density,(P t).symm_apply_apply,Ne,inv_eq_one]
  exact ht

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
