/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeCircles

/-! # Kernel detection using one scalar and every round filament -/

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

/-- Both tests are paired against the actual Fréchet derivative on
H¹⁹ × ℝ × loopSpan, and the area pairing uses H¹⁹ × H¹⁸.
The outer pressure row by itself suffices in the kernel hypothesis. -/
theorem Values.detect (v : Values i o j)
    {T : Map3} {ξ β : ℝ}
    (a : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (cover : core o.R o.z ⊆ K) (small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1)
    (pi : ∀ a u, 0 < i.R a u) (po : ∀ a u, 0 < o.R a u)
    (hp : 0 < μ) (pl : 0 < l) (p q : ℝ)
    {f : Space → ℝ} (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (c : i.ProjectedChange tr v.A v.B (periodPath Pair j)
      (l⁻¹ • (longitudeField + gradient f)))
    {b : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ} (inc : v.incident b l)
    (x : Pair) {y : ShapeDerivative i o (synthesis 19 x.1) (synthesis 19 x.2)}
    (motion : v.motion x y) (cd : ContDiff ℝ 2 y.shell.Y)
    (ker : (shapePart (v.pressure l p q) j x).2 = 0)
    (period : areaPair i o l x (periodPart (v.pressure l p q) j 1) = 0)
    (circles : ∀ u : ℝ → Space, ∀ ok : LoopOK K u, Round u →
      areaPair i o l x (incidentPart (v.pressure l p q) j (unit μ n ok)) = 0) : x = 0 := by
  have cp : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have co := cp.of_isClosed_subset isClosed_closure (closure_minimal cover cp.isClosed)
  have outer := v.exterior oo cover small po hp pl p q inc x y circles
  have second : x.2 = 0 := values_faithful (s := 19) (by norm_num) _ outer
  have row := (v.rows l p q motion).2
  rw [ker,show synthesis 18 0 = 0 from map_zero (values (s := 18) (by norm_num))] at row
  have pair := v.period pl p q c x.1
  rw [← second,Prod.mk.eta,period] at pair
  have first := interior_detect a irr oi oo co nest ran pi reg y
    (synthesis_smooth (by norm_num) x.1) (synthesis_periodic x.1) cd row outer pair
  exact Prod.ext (values_faithful (s := 19) (by norm_num) x.1 first) second

def Detected (i o : CurvedFace) (l : ℝ)
    (F : (Pair × ℝ) × loopSpan K n μ → Pair) (j : loopSpan K n μ) :=
  ∀ x : Pair, (shapePart F j x).2 = 0 →
    areaPair i o l x (periodPart F j 1) = 0 →
    (∀ u : ℝ → Space, ∀ ok : LoopOK K u, Round u →
      areaPair i o l x (incidentPart F j (unit μ n ok)) = 0) → x = 0

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
