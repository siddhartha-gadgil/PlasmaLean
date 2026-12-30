/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeInterior

/-! # The physical area pairing at adjacent Sobolev orders -/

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

/-- In these coordinates a coefficient vector represents its Sobolev-weighted
synthesis. The two occurrences in the pairing refer to orders r+1 and r. -/
abbrev Pair := ScalarModes × ScalarModes

def pairing {r : ℕ} (hr : 4 ≤ r) (i o : CurvedFace) (l : ℝ) : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ :=
  let t := spectralTrace hr
  let hs : 4 ≤ r+1 := by omega
  pairingProduct i o (values hs) (values hs) t.row t.row (synthesis_continuous hs)
    (synthesis_continuous hs) (synthesis_continuous hr) (synthesis_continuous hr) l

variable {r : ℕ} {l : ℝ}

theorem pairing_eq (hr : 4 ≤ r) (i o : CurvedFace) (l : ℝ) (x y : Pair) :
    pairing hr i o l x y = l * (weightedRow i (synthesis (r+1) x.1) (synthesis r y.1)
      + weightedRow o (synthesis (r+1) x.2) (synthesis r y.2)) := rfl

theorem pairing_right (hr : 4 ≤ r) (i o : CurvedFace) (l : ℝ) (x : Pair) :
    Continuous (pairing hr i o l x) := by
  let t := spectralTrace hr
  have hs : 4 ≤ r+1 := by omega
  change Continuous (fun y : Pair => l * (weightedRow i (synthesis (r+1) x.1) (synthesis r y.1)
      + weightedRow o (synthesis (r+1) x.2) (synthesis r y.2)))
  exact continuous_const.mul
    (((area_continuous i (synthesis_continuous hs x.1) t.row (synthesis_continuous hr)).comp
      continuous_fst).add
    ((area_continuous o (synthesis_continuous hs x.2) t.row (synthesis_continuous hr)).comp
      continuous_snd))

theorem pairing_perfect (hr : 4 ≤ r) (i o : CurvedFace) (pl : 0 < l) :
    (∀ y, (∀ x, pairing hr i o l x y = 0) → y = 0) ∧
      Function.Injective (pairing hr i o l) := by
  have hs : 4 ≤ r+1 := by omega
  let t := spectralTrace hr
  have tv {s : ℕ} (h : 4 ≤ s) : CoversTests (synthesis s) :=
    fun g c p => synthesis_inversion h c.continuous p (realLoad_summable _ c p)
  exact pairingProduct_tests i o (values hs) (values hs) t.row t.row
    (synthesis_continuous hs) (synthesis_continuous hs)
    (synthesis_continuous hr) (synthesis_continuous hr) pl
    synthesis_periodic synthesis_periodic synthesis_periodic synthesis_periodic
    (values_faithful hs) (values_faithful hs) t.faithful t.faithful
    (tv hs) (tv hs) (tv hr) (tv hr)

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
