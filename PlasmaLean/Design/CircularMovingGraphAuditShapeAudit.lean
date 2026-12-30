/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeOperator

/-! # Detection at a pressure derivative from the four trace paths -/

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

/-- No inverse, Fredholm, symbol or cokernel assumption is needed to
prove detection. The two height rows, scalar and circle tests refer to
the same derivative. -/
theorem Values.audit (v : Values i o j)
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
    e.Rows L ∧ (∀ x g, areaPair i o l x (L g) = areaPair i o l g (L x)) ∧
    Detected i o l F j := by
  intro F L
  have smooth := v.smooth l p q
  have rows : e.Rows L := fun x => v.rows l p q (motion x)
  refine ⟨smooth,Prod.ext (tr.balance i v.A v.B _ pl ji v.vi)
    (tr.balance o v.C v.D _ pl jo v.vo),blocks _ _ smooth,rows,e.symmetric rows l,?_⟩
  intro x
  exact v.detect a irr e.oi e.oo e.nest ran cover small pi po hp pl p q reg c inc x
    (motion x) (spectral_shape_regular i o e.oi e.oo e.ci e.co e.nest le_rfl x)

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
