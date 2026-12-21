/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireField
public import PlasmaLean.Design.CircularCoilVacuum
public import PlasmaLean.Theory.Fields.FilamentSmooth

/-! # Maxwell equations throughout a smooth current winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

/-- The source-parameter derivative integrates to zero around the closed loop.
The remaining term in the curl is the radial average of the tangent current. -/
theorem wire_maxwell {f : ℝ → ℝ} {K : Set Space} {γ : ℝ → Space}
    (hf : ContDiff ℝ ∞ f) (ok : LoopOK K γ) (μ b : ℝ) (x : Space) :
    divergence (fderiv ℝ (wireField f μ b γ) x) = 0 ∧
    curl (fderiv ℝ (wireField f μ b γ) x) = μ • wireCurrent f b γ x := by
  let M := fun t => fderiv ℝ (wireKernel f) (x - γ t)
  let L := fun t => (crossBilinear (deriv γ t)).comp (M t)
  let j := fun t => wireWeight f (‖x - γ t‖^2) • deriv γ t
  have sm := wireKernel_smooth hf
  have cg := ok.1.continuous
  have cv := ok.1.continuous_deriv (by simp)
  have cM : Continuous M :=
    (sm.continuous_fderiv (by simp)).comp (continuous_const.sub cg)
  have cL : Continuous L := (crossBilinear.continuous.comp cv).clm_comp cM
  have df : HasFDerivAt (wireField f μ b γ) ((μ*b/(4*π)) • ∫ t in (0:ℝ)..2*π, L t) x :=
    (hasFDerivAt_intervalIntegral_comp_sub (a := 0) (b := 2*π) (x := x)
      (wireKernel f) isOpen_univ
      (sm.of_le (by simp)).contDiffOn cg.continuousOn
      (crossBilinear.continuous.comp cv).continuousOn
      (fun _ _ => mem_univ _)).const_smul (μ*b/(4*π))
  have hint : IntervalIntegrable L volume 0 (2*π) := cL.intervalIntegrable (0 : ℝ) (2*π)
  rw [df.fderiv]
  constructor
  · rw [divergence, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    rw [intervalIntegral.integral_congr
      (f := fun t => divergenceCLM (L t)) (g := fun _ => (0 : ℝ))
      (fun t _ => divergence_cross_wire hf (deriv γ t) (x - γ t))]
    simp
  · have hM : Continuous (fun t => M t (deriv γ t)) := cM.clm_apply cv
    have diff (t : ℝ) : HasDerivAt (fun u => wireKernel f (x - γ u))
        (-(M t (deriv γ t))) t := by
      have h := (sm.differentiable (by simp) (x - γ t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).sub (ok.1.differentiable (by simp) t).hasDerivAt)
      simpa [Function.comp_def, M] using h
    have telescopes : (∫ t in (0:ℝ)..2*π, -(M t (deriv γ t))) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => diff t) (hM.neg.intervalIntegrable _ _)]
      simp [show γ (2*π) = γ 0 by simpa using ok.2.1 0]
    have hc (t : ℝ) : curlCLM (L t) = j t + -(M t (deriv γ t)) := by
      rw [← sub_eq_add_neg]
      exact curl_cross_wire hf (deriv γ t) (x - γ t)
    have cj : Continuous j := by
      have e : j = fun t => curlCLM (L t) + M t (deriv γ t) :=
        funext fun t => by rw [hc]; simp
      rw [e]
      exact (curlCLM.continuous.comp cL).add hM
    rw [curl, map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
    rw [intervalIntegral.integral_congr (f := fun t => curlCLM (L t))
      (g := fun t => j t + -(M t (deriv γ t))) (fun t _ => hc t),
      intervalIntegral.integral_add (g := fun t => -(M t (deriv γ t)))
        (cj.intervalIntegrable _ _) (hM.neg.intervalIntegrable _ _),
      telescopes,add_zero,wireCurrent,smul_smul,mul_div_assoc]

end PlasmaLean.Circular.CoilControl
