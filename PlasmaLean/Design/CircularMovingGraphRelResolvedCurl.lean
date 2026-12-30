/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDeparture
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffTest

/-! # A local Maxwell error bound from the curl of a magnetic field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

open Metric Vacuum


open Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior Kirchhoff

theorem curl_mag {B : Space → Space} (x : Space) (d : DifferentiableAt ℝ B x) :
    curlFull (magnetic ∘ B) x = injection (fieldCurl B x) := by
  simp only [curlFull,Pi.add_apply,curlPart,fderiv_comp x magnetic.differentiableAt d,
    magnetic.fderiv,ContinuousLinearMap.comp_apply]
  ext i
  fin_cases i <;> simp [block,magnetic,injection,coord,fieldCurl,curlOp,coordVec] <;> ring

/-- A pointwise bound on curl controls the local graph norm, without
any global square-integrability assumption on the derivative. -/
theorem departure_of_curl {a : Space} {R C : ℝ} {B : Space → Space} {u : State}
    (c : ContDiff ℝ 1 B) (p : 0 ≤ R)
    (z : ∀ x ∈ ball a R, ‖fieldCurl B x‖ ≤ C)
    (e : ∀ᵐ x, x ∈ ball a R → u x = magnetic (B x)) :
    Departure u a R (volume.real (ball (0:Space) R) * (‖injection‖*C)^2) := by
  obtain ⟨G,d,k,h⟩ := CurvedFace.cut_regular (isCompact_closedBall a R)
    isOpen_univ (subset_univ _) (by norm_num) c.contDiffOn
  let g := magnetic ∘ G
  have cg : ContDiff ℝ 1 g := magnetic.contDiff.comp d
  have kg : HasCompactSupport g := k.comp_left (map_zero magnetic)
  have m : MemLp g 2 volume := cg.continuous.memLp_of_hasCompactSupport kg
  have b := curl_reg cg kg
  have n : MemLp (curlFull g) 2 volume :=
    (((b 0).1.add (b 1).1).add (b 2).1).memLp_of_hasCompactSupport
      (((b 0).2.add (b 1).2).add (b 2).2)
  refine ⟨m.toLp _, n.toLp _, classical_graph cg kg m.coeFn_toLp n.coeFn_toLp, local_eq ?_,?_⟩
  · filter_upwards [e,m.coeFn_toLp] with x j i r
    rw [j r,i]
    exact congrArg magnetic (h x (ball_subset_closedBall r)).self_of_nhds.symm

  rw [local_norm,ballEnergy,show volume.real (ball (0:Space) R) = volume.real (ball a R)
    by rw [Measure.addHaar_real_ball _ _ p,Measure.addHaar_real_ball _ _ p]]
  rw [← smul_eq_mul,← setIntegral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrableOn_const measure_ball_lt_top.ne) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae n.coeFn_toLp] with x r j
  rw [j,curl_mag x (d.differentiable (by simp) x)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (injection.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [fieldCurl,(h x (ball_subset_closedBall r)).fderiv_eq]
  exact z x r

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
