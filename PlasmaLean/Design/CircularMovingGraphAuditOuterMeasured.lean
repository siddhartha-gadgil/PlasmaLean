/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditOuterScaleFamily
public import PlasmaLean.Design.CircularJumpGeometry

/-! # The physical meridional period and relative momentum on every outer torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open PlasmaLean.Circular.Construction.Flow.Cauchy
open Newton.OuterAudit
open SecantAudit
open scoped RealInnerProductSpace
variable {K : ℝ → Map3} {B : Space → Space} {W Y : Set ℝ}
    {t m M β x y s C : ℝ} {S : ℝ → MetricSheet t m M β}

/-- At every pair of allowed labels the number used in the secant estimate
is the physical meridional period divided by 2πℓ. The relative momentum
estimate holds for the unique outer field on the positive branch. -/
theorem measured_outer (a : OuterAudit.Family K B S W Y s C)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ W) (hy : y ∈ Y) :
    ∃ T : WindingTrace (K x) (B ∘ K x) t y (S x).r (theta (S x) y),
      (∀ ℓ u : ℝ, (∫ v in 0..2*π, ⟪ℓ • T.X (v,u), fderiv ℝ (K x) (v,u) (1,0)⟫) =
        ℓ * (2*π*theta (S x) y)) ∧
      (∀ z, |⟪T.X z - B (K x z), fderiv ℝ (K x) z (1,0)⟫ -
        (theta (S x) y - β)| ≤ C*t) ∧
      ∀ {r b : ℝ}, 0 < r → ∀ V : WideTrace (K x) (B ∘ K x) t y r b,
        theta (S x) y = b ∧ fderiv ℝ T.F = fderiv ℝ V.F ∧ T.X = V.X := by
  obtain ⟨metric,d,base⟩ := a.matchField x hx
  obtain ⟨⟨G,ins,af,aa⟩,_,err⟩ := a.estimates.absolute hx hy ht.1
  have p : ∃ H : TiltGraph ((S x).g.H t) ((S x).g.V t) (1/2) 2 y (theta (S x) y),
      (S x).g.Winding t y (S x).r (theta (S x) y) H ∧ AnalyticOnNhd ℝ H.F univ ∧
        AnalyticOnNhd ℝ H.A univ ∧ ∀ z,
          |(fderiv ℝ H.F z (1,0) - fderiv ℝ d.F z (1,0)) - (theta (S x) y - β)| ≤ C*t := by
    have pos : ∀ z, 0 < (S x).g.c z := by rw [metric]; exact (induced_pos d.imm).1
    refine ⟨G,MetricData.winding pos (S x).pos G ?_,af,aa,?_⟩
    · rw [← (S x).safe]
      exact ins
    · rw [← base]
      exact (err _ G ins).2
  rw [metric] at p
  obtain ⟨H,g,pf,pa,e⟩ := p
  obtain ⟨T,f,_⟩ := AffineSurface.realizeWithLabels d g pf pa
  obtain ⟨Z⟩ := AffineSurface.of_marked d
  refine ⟨T,T.period,?_,fun pr v => unique_trace d.imm Z.reg ht v T pr (S x).pos⟩
  intro z
  rw [inner_sub_left,T.dual,f]
  change |(fderiv ℝ H.F z (1,0) - ⟪(B ∘ K x) z,fderiv ℝ (K x) z (1,0)⟫) - _| ≤ _
  rw [d.pot]
  exact e z

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
