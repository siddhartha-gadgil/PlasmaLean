/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGaugeVolume

/-! # Uniform passage of the magnetic work on each physical face -/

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


variable {i : CurvedFace} {Ψ : Space ≃ₜ Space} {g : Label}

theorem on_face (A : Gauge Q d) (r : RegularMove Ψ) (s : WallPath.Side D B)
    (j : range (movedPoint Ψ i) ⊆ closure D) (μ τ : ℝ) :
    OnFace i (A.trace Ψ i B μ τ) := by
  obtain ⟨Z,e⟩ := extend s
  constructor
  · have p : A.trace Ψ i B μ τ = pressure Z A.q A.div μ τ ∘ movedPoint Ψ i := by
      funext x
      simp only [trace,Function.comp_apply,pressure,e.eq (j (mem_range_self x))]
    rw [p]
    refine Continuous.comp ?_ (r.point_smooth i).continuous
    unfold pressure
    exact (continuous_const.mul A.smooth.continuous).add
      (continuous_const.mul (e.smooth.continuous.inner A.continuous))
  intro x y h
  simp only [trace,Function.comp_apply,movedPoint,h]

theorem Recovery.face (r : RegularMove Ψ) (s : WallPath.Side D B)
    (j : range (movedPoint Ψ i) ⊆ closure D) (μ τ : ℝ) (c : Continuous g) :
    Tendsto (fun n => boundary Ψ i (traceP Ψ i B (R.state n) μ τ) g) atTop
      (𝓝 (boundary Ψ i (A.trace Ψ i B μ τ) g)) := by
  obtain ⟨Z,e⟩ := extend s
  have a := (r.area_smooth i).continuous
  have l := (r.point_smooth i).continuous
  unfold boundary
  refine WallPath.limit_integral (isCompact_Icc.prod isCompact_Icc) WallL2.ae_cell
    (fun n => a.mul ((trace_cont r s j (R.state n) μ τ).mul c))
    (a.mul ((A.on_face r s j μ τ).1.mul c)) ?_
  intro x
  have b := (R.convergence (movedPoint Ψ i x)).comp (tendsto_id.prodMap (l.tendsto x))
  have y : Tendsto (fun t : ℕ × Plane => movedPoint Ψ i t.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (movedPoint Ψ i x)) := (l.tendsto x).comp tendsto_snd
  have d := (A.smooth.continuous.tendsto _).comp y
  have m := (e.smooth.continuous.tendsto _).comp y
  simp only [trace,traceP,Function.comp_apply,pressure,R.div,← e.eq (j (mem_range_self _))]
  exact ((a.tendsto x).comp tendsto_snd).mul (((tendsto_const_nhds.mul d).add
    (tendsto_const_nhds.mul (m.inner b))).mul ((c.tendsto x).comp tendsto_snd))

end Gauge

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
