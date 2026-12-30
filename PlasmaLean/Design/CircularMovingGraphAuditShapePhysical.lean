/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeConversion

/-! # Shape derivative and circle detection in outward, physical conventions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {l p q : ℝ} {j : loopSpan K n μ}

/-- Shape and detection for the residual with the inner pressure first,
heights increasing toward the exterior and s the fractional change in the
middle field. The field coefficients already use physical incident data. -/
theorem Values.physical_result (v : Values i o j)
    {T : Map3} {ξ β : ℝ}
    (a : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (e : Region i o) (ran : range o.toTestFace.map = range T)
    (cover : core o.R o.z ⊆ K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    (pi : ∀ a u, 0 < i.R a u) (po : ∀ a u, 0 < o.R a u)
    (hp : 0 < μ) (pl : 0 < l) (ji : i.BaseJump l μ p q) (jo : o.BaseJump l μ q 0)
    {f : Space → ℝ} (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (c : i.ProjectedChange tr v.A v.B (periodPath Pair j)
      (l⁻¹ • (longitudeField + gradient f)))
    {b : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ} (inc : v.incident b l)
    (motion : ∀ x, v.motion x (e.shape x)) (pos : 0 < flowPeriod i) :
    let F := v.physical l p q
    let L := shapePart F j
    ContDiffAt ℝ 1 F (0,j) ∧ F (0,j) = 0 ∧
    HasFDerivAt F ((L.coprod (periodPart F j)).coprod (incidentPart F j)) (0,j) ∧
    L = (l^2/μ) • shapePart (v.pressure l p q) j ∧ Shape i o L ∧ Detected i o 1 F j := by
  obtain ⟨_,zero,_,_,shape,det⟩ := v.linearized a irr e ran cover small pi po hp pl ji jo reg c inc motion
  have factor : 0 < l^2/μ := by positivity
  have neg : -(l^2/μ) ≠ 0 := neg_ne_zero.mpr factor.ne'
  intro F L
  have smooth := v.physical_smooth l p q
  refine ⟨smooth,?_,blocks _ _ smooth,v.physical_shape l p q,?_,?_⟩
  · simp only [F,physical,outward_base,zero,smul_zero]
  · unfold L F
    rw [v.physical_shape]
    exact shape.scale factor
  intro x ker period coils
  unfold F at ker period coils
  rw [v.physical_shape] at ker
  have k : (shapePart (v.pressure l p q) j x).2 = 0 := by
    change (l^2/μ) • (shapePart (v.pressure l p q) j x).2 = 0 at ker
    exact (smul_eq_zero.mp ker).resolve_left factor.ne'
  have test {w : Pair} (z : areaPair i o 1 x w = 0) : areaPair i o l x w = 0 := by
    rw [pairing_eq,one_mul] at z
    rw [pairing_eq,z,mul_zero]
  refine det x k (test ?_) ?_
  · rw [v.physical_period,map_smul,map_smul] at period
    exact (smul_eq_zero.mp ((smul_eq_zero.mp period).resolve_left neg)).resolve_left
      (mul_pos pl pos).ne'
  intro u ok r
  have z := coils u ok r
  rw [v.physical_incident,map_smul] at z
  exact test ((smul_eq_zero.mp z).resolve_left neg)

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
