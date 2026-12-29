/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchEnvelopeGrowth

/-! # Averaging forces zero second variation at some maximizer of every probe -/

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

namespace Envelope

variable {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    {D : Set E} {S : Set Z}
    {F G H : ℝ → Z → E → ℝ} {t s : ℝ} {x : E} {z : Z} {A B : Z → ℝ}



variable [MeasurableSpace Z] [OpensMeasurableSpace Z] [T2Space Z]
    {ν : Measure Z} [IsFiniteMeasureOnCompacts ν]
    (a : Family D F G H) (k : IsCompact S)
include a k

theorem Family.integrated {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ),
      (∫ z in S, slopeValue D F s z ∂ν) ≤ (∫ z in S, slopeValue D F t z ∂ν) -
        t/2 * ((∫ z in S, floorValue D F H z ∂ν) - ν.real S * ε) := by
  filter_upwards [a.growth k p] with t ht
  filter_upwards [ht] with s hs
  have q {f : Z → ℝ} (c : Continuous f) : IntegrableOn f S ν :=
    c.continuousOn.integrableOn_compact k
  refine (setIntegral_mono_on (q (a.slope s)) (q (a.limit t ε)) k.measurableSet hs).trans_eq ?_
  unfold limitValue
  rw [integral_sub (q (a.slope t))
      (q (f:=fun z => t/2 * (floorValue D F H z - ε)) (continuous_const.mul (a.floor.sub continuous_const))),integral_const_mul,
    integral_sub (q a.floor) (q continuous_const),setIntegral_const,smul_eq_mul]

theorem Family.flat
    (w : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ z in S, topValue D F t z ∂ν) =
      ∫ z in S, topValue D F 0 z ∂ν) :
    (∫ z in S, floorValue D F H z ∂ν) = 0 := by
  have q : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ z in S, slopeValue D F t z ∂ν) = 0 := by
    filter_upwards [w] with t ht
    unfold slopeValue
    rw [integral_div,integral_sub ((a.top t).continuousOn.integrableOn_compact k)
      ((a.top 0).continuousOn.integrableOn_compact k),ht,sub_self,zero_div]
  have l (ε : ℝ) (p : 0 < ε) : (∫ z in S, floorValue D F H z ∂ν) ≤ ν.real S * ε := by
    obtain ⟨t,j,h,t₀⟩ := ((a.integrated (ν:=ν) k p).and
      (q.and self_mem_nhdsWithin)).exists
    obtain ⟨s,b,i⟩ := (j.and q).exists
    rw [i,h,zero_sub,neg_nonneg] at b
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right b (half_pos (show 0 < t from t₀)))
  have y : Tendsto (fun t : ℝ => ν.real S * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=ν.real S) (f:=𝓝[>] (0:ℝ))).mul
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
  exact le_antisymm (ge_of_tendsto y (Eventually.mono self_mem_nhdsWithin l))
    (integral_nonneg a.nonneg)

/-- No unique maximizing label or differentiable maximum is assumed.
The average is constant on a right neighborhood. Then somewhere among
the exact maximizers of each probe its second derivative vanishes. -/
theorem Family.witness [ν.IsOpenPosMeasure]
    (w : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ z in S, topValue D F t z ∂ν) =
      ∫ z in S, topValue D F 0 z ∂ν) (h : z ∈ interior S) :
    ∃ x ∈ D, F 0 z x = topValue D F 0 z ∧ H 0 z x = 0 := by
  have i : floorValue D F H =ᵐ[ν.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall a.nonneg)
      (a.floor.continuousOn.integrableOn_compact k)).mp (a.flat k w)
  apply a.attain
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset i)
    isOpen_interior a.floor.continuousOn continuousOn_const h

end Envelope

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
