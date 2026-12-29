/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThreshold

/-! # Zero flux of a curl across the outer sheet at C¹ regularity -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


open scoped Convolution


theorem smooth_approx {f : Space → Space} (cf : ContDiff ℝ 1 f) (kf : HasCompactSupport f) :
    ∃ u : ℕ → Space → Space, (∀ n, ContDiff ℝ 2 (u n)) ∧ ∀ x : Space,
      Tendsto (fun z : ℕ × Space => fderiv ℝ (u z.1) z.2) (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f x)) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pr (n) : 0 < r n := by unfold r; positivity
  let b : ℕ → ContDiffBump (0 : Space) := fun n =>
    ⟨r n / 2,r n,half_pos (pr n),half_lt_self (pr n)⟩
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := Space)
  let g (n : ℕ) := (b n).normed volume ⋆[L,volume] f
  have der (n x) : fderiv ℝ (g n) x =
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fderiv ℝ f) x := by
    exact (kf.hasFDerivAt_convolution_right L
      (b n).continuous_normed.locallyIntegrable cf x).fderiv
  refine ⟨g,fun n => (b n).hasCompactSupport_normed.contDiff_convolution_left L
    (b n).contDiff_normed cf.continuous.locallyIntegrable,?_⟩
  intro x
  have df := cf.continuous_fderiv one_ne_zero
  simp only [der]
  exact ContDiffBump.convolution_tendsto_right (φ := fun z : ℕ × Space => b z.1)
      (g := fun _ => fderiv ℝ f) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst)
      (Eventually.of_forall fun _ => df.aestronglyMeasurable)
      ((df.tendsto x).comp tendsto_snd) tendsto_snd

theorem curl_linear (U : Space → Space) :
    fieldCurl U = curlCLM ∘ fderiv ℝ U := by
  funext x
  rw [fieldCurl,Forms.curlOp_eq_curl]
  rfl

theorem curl_cont (c : ContDiff ℝ 1 V) : Continuous (fieldCurl V) := by
  rw [curl_linear]
  exact curlCLM.continuous.comp (c.continuous_fderiv one_ne_zero)

include u

theorem curl_flux (c : ContDiff ℝ 1 V) (k : HasCompactSupport V) :
    movedFlux Ψ o (fieldCurl V) = 0 := by
  obtain ⟨Y,g,r⟩ := smooth_approx c k
  have b (n : ℕ) : ContDiff ℝ 1 (fieldCurl (Y n)) := by
    rw [curl_linear]
    exact curlCLM.contDiff.comp ((g n).fderiv_right (by norm_num))
  have d (n : ℕ) : movedFlux Ψ o (fieldCurl (Y n)) = 0 := by
    have a := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co (b n)
    simp only [curl_solenoidal (g n),integral_zero] at a
    exact neg_eq_zero.mp a.symm
  have a := flux_limit u.reg o (fun n => (b n).continuous) (curl_cont c)
    (fun x => by
      simp only [curl_linear]
      exact (curlCLM.continuous.tendsto _).comp (r x))
  simp only [d] at a
  exact tendsto_nhds_unique a tendsto_const_nhds

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
