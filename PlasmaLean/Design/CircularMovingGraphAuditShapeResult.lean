/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeElliptic

/-! # The shape derivative and its pressure range -/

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

/-- Ellipticity is expressed by the order-one estimate and the coercivity
of the negative form modulo a fixed finite Fourier band. Both estimates
refer to the actual derivative, independent of the number of modes. -/
structure Shape (i o : CurvedFace) (L : Pair →L[ℝ] Pair) : Prop where
  symmetric : ∀ x g, areaPair i o 1 x (L g) = areaPair i o 1 g (L x)
  order : Region.OrderOne L
  garding : Region.Garding i o L
  fredholm : L.IsFredholm
  finite : FiniteDimensional ℝ L.ker
  smooth : ∀ x, L x = 0 → ContDiff ℝ ∞ (synthesis 19 x.1) ∧ ContDiff ℝ ∞ (synthesis 19 x.2)
  annihilator : ∀ y, y ∈ L.range ↔ ∀ x, L x = 0 → areaPair i o 1 x y = 0

theorem Region.result (e : Region i o) {L : Pair →L[ℝ] Pair} (a : e.Rows L) : Shape i o L :=
  ⟨e.symmetric a 1,e.order_one a,e.garding a,(e.index_zero a).1,
    (e.index_zero a).1.finite_ker,fun _ => e.kernel_smooth a,e.range_iff a one_pos⟩

theorem Values.linearized (v : Values i o j)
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
    (motion : ∀ x, v.motion x (e.shape x)) :
    let F := v.pressure l p q
    let L := shapePart F j
    ContDiffAt ℝ 1 F (0,j) ∧ F (0,j) = 0 ∧
    HasFDerivAt F ((L.coprod (periodPart F j)).coprod (incidentPart F j)) (0,j) ∧
    e.Rows L ∧ Shape i o L ∧ Detected i o l F j := by
  obtain ⟨smooth,zero,df,rows,_,det⟩ := v.audit a irr e ran cover small pi po hp pl ji jo reg c inc motion
  exact ⟨smooth,zero,df,rows,e.result rows,det⟩

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
