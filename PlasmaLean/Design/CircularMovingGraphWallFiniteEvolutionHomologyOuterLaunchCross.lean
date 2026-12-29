/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTestMetric

/-! # The mixed vacuum stress term is an orthogonal projection pairing -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {B V X Y Z : Space → Space} {x : Space} {R Q : ℝ → Space ≃ₜ Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
open scoped ShapeCoefficient
variable {d : ℝ × Space}


theorem variation_mem (s : Side D B) (c : ContDiff ℝ 1 Z) :
    MemLp (fun x => -(firstVariation Z x (B x))) 2 (volume.restrict D) := by
  have h := c.continuous_fderiv one_ne_zero
  have d : Continuous (fieldDiv Z) := by
    unfold fieldDiv
    simp_rw [← trace_eq_div]
    exact (TauCeti.traceCLM ℝ Space).continuous.comp h
  have a : Continuous (firstVariation Z) :=
    ((d.smul continuous_const).sub h).sub (adjoint_smooth.continuous.comp h)
  exact (shell_mem s.cp (a.continuousOn.clm_apply s.cont).neg).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)

theorem variation_project (s : Side D B) (c : ContDiff ℝ 1 Z) :
    (invisibleSpace D).starProjection ((variation_mem s c).toLp _) = hidden s c := by
  let a := (variation_mem s c).toLp _
  let w := (frozen_mem s c).toLp _
  obtain ⟨Ω,op,sub,cb⟩ := s.ext
  have vis : a - w ∈ (invisibleSpace D)ᗮ := by
    apply gradient_visible s.cp s.md op sub (cb.inner ℝ c.contDiffOn)
    have eq : (fun y => cross (B y) (Z y)) = -fun y => cross (Z y) (B y) := by
      funext y
      ext k
      fin_cases k <;> simp [Fields.cross,crossProduct] <;> ring
    filter_upwards [Lp.coeFn_sub a w,(variation_mem s c).coeFn_toLp,
      (frozen_mem s c).coeFn_toLp,ae_restrict_mem s.md] with x h hx hu m
    have base := eulerian_curl ((cb.contDiffAt (op.mem_nhds (sub (subset_closure m)))).differentiableAt
      one_ne_zero) (c.differentiable one_ne_zero x) (s.curl x m) (s.div x m)
    have neg : fieldCurl (fun y => cross (B y) (Z y)) x = -frozen Z B x := by
      rw [eq,fieldCurl,fderiv_neg,frozen,fieldCurl,Forms.curlOp_eq_curl,Forms.curlOp_eq_curl]
      exact map_neg curlCLM _
    rw [neg] at base
    rw [h]
    change a x - w x = _
    rw [show a x = _ from hx,show w x = _ from hu]
    exact by rw [← neg_eq_iff_eq_neg.mpr base]; abel
  have j := (invisibleSpace D).starProjection_apply_eq_zero_iff.mpr vis
  rw [map_sub,sub_eq_zero] at j
  exact j

theorem stress_cross (s : Side D B) (c : ContDiff ℝ 1 Z) (z : R 0 = Homeomorph.refl _)
    {A : Op D} (m : Acts D (stressMetric R Z 0) A)
    {w : ShellL2 D} (hw : w ∈ invisibleSpace D) :
    ⟪A ((side_mem s).toLp B),w⟫ + ⟪A w,(side_mem s).toLp B⟫ = ⟪hidden s c,w⟫ := by
  rw [← variation_project s c,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hw]
  let b := (side_mem s).toLp B
  rw [L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner (𝕜:=ℝ) (A b) w)
      (L2.integrable_inner (𝕜:=ℝ) (A w) b)]
  apply integral_congr_ae
  filter_upwards [m b,m w,(side_mem s).coeFn_toLp,
    (variation_mem s c).coeFn_toLp] with x hb hw e i
  rw [hb,hw,i]
  change ⟪stressMetric R Z 0 x (b x),w x⟫ + ⟪stressMetric R Z 0 x (w x),b x⟫ = _
  rw [stress_metric_zero z,show b x = _ from e]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
