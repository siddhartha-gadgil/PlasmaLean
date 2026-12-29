/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointJet
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointModes
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointDense

/-! # Time dependent angular density via two translated operator jets -/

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

open FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} {t : ℝ}



namespace JointOrbit

theorem recover (a : JointOrbit M L) :
    ∃ A : ℝ → E →L[ℝ] ℝ, ContDiffAt ℝ 3 A 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ k, A t (M (probe k)) = weight k * L t (probe k) := by
  obtain ⟨F,c,d⟩ := a.orbit 0
  obtain ⟨X,x,h⟩ := a.jet (1,0)
  obtain ⟨Y,y,g⟩ := a.jet (0,1)
  let Z := fun t : ℝ => F (t,0)
  have z : ContDiffAt ℝ 3 Z 0 := (c.of_le (by norm_num : (3:ℕ∞ω) ≤ 13)).comp
    (f:=fun t : ℝ => (t,(0:ℝ))) 0 (contDiffAt_id.prodMk contDiffAt_const)
  have j : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨_,(z.sub x).sub y,?_⟩
  filter_upwards [h,g,j.eventually d] with t b f q k
  have w : L t (probe k) = Z t (M (probe k)) := by
    simpa only [smul_zero,add_zero] using q _ (probe_smooth k) (probe_periodic k)
  change Z t (M (probe k)) - X t (M (probe k)) - Y t (M (probe k)) = _
  simp only [b,f,← w,angularRate,weight]
  ring

/-- Two tenth angular derivatives yield joint C³ regularity. -/
theorem representation (a : JointOrbit M L) :
    ∃ f : ℝ → Plane → ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ z, ContDiffAt ℝ 3 (Function.uncurry f) (t,z)) ∧ Periodic (f t) ∧
      ∀ h, ContDiff ℝ 2 h → Periodic h →
        L t h = ∫ z, f t z * h z ∂cellMeasure := by
  obtain ⟨A,c,h⟩ := a.recover
  obtain ⟨B,b⟩ := a.modes
  let x := fun t => ((2*π)^2)⁻¹ • B (A t)
  have s : ContDiffAt ℝ 3 x 0 :=
    (contDiffAt_const (c:=((2*π)^2)⁻¹)).smul (B.contDiff.contDiffAt.comp _ c)
  refine ⟨fun t => synthesis 7 (x t),?_⟩
  filter_upwards [s.eventually (by simp),h,a.linear] with t q e r
  refine ⟨fun z => ?_,synthesis_periodic _,fun _ p l =>
    r.represent (synthesis_continuous (by norm_num) _) ?_ p l⟩
  · exact (synthesis_joint (m:=3) (s:=7) (by norm_num)).contDiffAt.comp (t,z)
      ((q.comp (t,z) contDiffAt_fst).prodMk contDiffAt_snd)
  intro k
  rw [realLoad_synthesis (by norm_num)]
  change (2*π)^2 * (((2*π)^2)⁻¹ * B (A t) k / R k 0 ^ 7) = _
  rw [b,coefficient,e]
  have p := zero_lt_one.trans_le (one_le k 0)
  have w := weight_pos k
  field_simp

end JointOrbit

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
