/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGauge

/-! # Passing magnetic work and curl through a gradient approximation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

namespace Gauge
variable {A : Gauge Q d} (R : Recovery A)


theorem Recovery.pair (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : Continuous V) :
    Tendsto (fun n => ∫ x in D, ⟪(R.fields n) x,V x⟫) atTop
      (𝓝 (∫ x in D, ⟪Q x,V x⟫)) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt (cp.measure_lt_top (μ := volume))⟩
  have t : Tendsto (fun n => ∫ x in D, ⟪(R.state n).q x,V x⟫) atTop
      (𝓝 (∫ x in D, ⟪A.q x,V x⟫)) :=
    WallPath.limit_integral cp ((ae_restrict_mem md).mono (fun _ h => subset_closure h))
      (fun n => (R.state n).magnetic.continuous.inner c) (A.continuous.inner c)
      (fun x => (R.convergence x).inner ((c.tendsto x).comp tendsto_snd))
  have e : (∫ x in D, ⟪Q x,V x⟫) = ∫ x in D, ⟪A.q x,V x⟫ := by
    apply integral_congr_ae
    filter_upwards [A.read] with x h
    rw [h]
    rfl
  rw [e]
  refine t.congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
  filter_upwards [(R.state n).read] with x h
  rw [h]

/-- The curl is intrinsic and is a continuous representative of the weak
curl of the actual L² field. -/
theorem actual (A : Gauge Q d) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (a : ContDiff ℝ 1 V) (t : tsupport V ⊆ interior D) :
    (∫ x in D, ⟪fieldCurl A.base x,V x⟫) = ∫ x in D, ⟪Q x,fieldCurl V x⟫ := by
  obtain ⟨R⟩ := A.recover cp
  have e := R.pair cp md (Audit.curl_cont a)
  refine tendsto_nhds_unique (e.congr' (f₂ := fun _ =>
    ∫ x in D, ⟪fieldCurl A.base x,V x⟫) ?_) tendsto_const_nhds |>.symm
  filter_upwards with n
  rw [← R.curl n,← cross_div_zero cp a (R.state n).magnetic t]
  apply integral_congr_ae
  filter_upwards [(R.state n).read] with x h
  rw [h,real_inner_comm]

theorem Recovery.volume (s : WallPath.Side D B) (w : ShellL2 D)
    (μ τ ρ : ℝ) (c : ContDiff ℝ 1 V) :
    Tendsto (fun n => weakWork B (R.fields n) d w μ τ ρ V) atTop
      (𝓝 (weakWork B Q d w μ τ ρ V)) := by
  obtain ⟨Z,e⟩ := extend s
  have a : ContDiff ℝ 1 (fun z => cross (V z) (Z z)) :=
    (crossBilinear.contDiff.comp c).clm_apply e.smooth
  have t : Continuous (frozen V Z) := Audit.curl_cont a
  have j (q : ShellL2 D) : (∫ x in D, ⟪q x,frozen V B x⟫) = ∫ x in D, ⟪q x,frozen V Z x⟫ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem s.md] with x hx
    rw [e.frozen V (subset_closure hx)]
  simp only [weakWork,Audit.magnetic,j]
  exact ((tendsto_const_nhds.mul (R.pair s.cp s.md t)).add tendsto_const_nhds).sub
    tendsto_const_nhds

end Gauge

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
