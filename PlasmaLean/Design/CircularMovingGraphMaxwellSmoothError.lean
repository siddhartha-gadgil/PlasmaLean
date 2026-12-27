/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStability
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Consistency of Maxwell smoothing for time-dependent local sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



namespace Kernel

theorem blend_sub (k : Kernel) (U V : State) : k.blend (U-V) = k.blend U - k.blend V := by
  unfold blend
  rw [← integral_sub (k.blend_int U) (k.blend_int V)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e : moved y (U-V) = moved y U - moved y V :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume y)).map_sub U V
  simp only [e,smul_sub]

variable {a : Space} {R h : ℝ} {k : Kernel}

theorem UnitAt.contraction (p : k.UnitAt h) : LipschitzWith 1 k.blend := by
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [dist_eq_norm,dist_eq_norm,← blend_sub,NNReal.coe_one,one_mul]
  exact k.blend_le _ p

theorem UnitAt.error (p : k.UnitAt h) (V : State) : ‖k.blend V - V‖ ≤ ‖V‖ + ‖V‖ :=
  (norm_sub_le ..).trans (add_le_add (k.blend_le _ p) le_rfl)

theorem UnitAt.local_error (p : k.UnitAt h) (d : h ≤ 1)
    {J : Current} {U : State} (V : State)
    (r : ∀ᵐ x, x ∈ ball a (R+1) → J x = U x) :
    ‖localization a R (k.source J - V)‖ ≤ ‖U - V‖ + ‖k.blend V - V‖ := by

  rw [map_sub,local_source p d r,← map_sub]
  refine (localization_bound ..).trans ((norm_sub_le_norm_sub_add_norm_sub _ (k.blend V) _).trans ?_)
  rw [← blend_sub]
  exact add_le_add (k.blend_le _ p) le_rfl

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} {j : X → State}

theorem UnitAt.int_error (p : k.UnitAt h) (b : Integrable j σ) :
    Integrable (fun x => ‖k.blend (j x) - j x‖) σ := by
  refine (b.norm.add b.norm).mono'
    ((p.contraction.continuous.comp_aestronglyMeasurable
      b.aestronglyMeasurable).sub b.aestronglyMeasurable).norm ?_
  exact ae_of_all _ (fun x => by simpa only [norm_norm,Pi.add_apply] using p.error (j x))

theorem error_limit {k : ℕ → Kernel} {h : ℕ → ℝ}
    (p : ∀ n, (k n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0)) (b : Integrable j σ) :
    Tendsto (fun n => ∫ x, ‖(k n).blend (j x) - j x‖ ∂σ) atTop (𝓝 0) := by
  have z : (∫ _ : X, (0:ℝ) ∂σ) = 0 := by simp
  rw [← z]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖j x‖+‖j x‖)
    (fun n => ((p n).int_error b).aestronglyMeasurable) (b.norm.add b.norm) ?_ ?_

  · exact fun n => ae_of_all _ fun x => by simpa only [norm_norm] using (p n).error (j x)
  filter_upwards with x
  simpa only [sub_self,norm_zero] using
    ((blend_tendsto p d (tendsto_const_nhds (x:=j x))).sub_const (j x)).norm

/-- Time-integrated local convergence of smoothed physical currents from
convergence of finite-energy representatives on the enlarged ball. -/
theorem source_limit {k : ℕ → Kernel} {h : ℕ → ℝ}
    {J : ℕ → X → Current} {U : ℕ → X → State}
    (p : ∀ n, (k n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (b : Integrable j σ) (m : ∀ n, Integrable (fun x => ‖U n x - j x‖) σ)
    (r : ∀ n, ∀ᵐ t ∂σ, ∀ᵐ x, x ∈ ball a (R+1) → J n t x = U n t x)
    (e : Tendsto (fun n => ∫ x, ‖U n x - j x‖ ∂σ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, ‖localization a R ((k n).source (J n t) - j t)‖ ∂σ)
      atTop (𝓝 0) := by
  have l := e.add (error_limit p d b)
  rw [zero_add] at l
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ l
  filter_upwards [d.eventually (gt_mem_nhds zero_lt_one)] with n g
  rw [← integral_add (m n) ((p n).int_error b)]
  refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
    ((m n).add ((p n).int_error b)) ?_
  filter_upwards [r n] with t y
  exact (p n).local_error g.le _ y

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
