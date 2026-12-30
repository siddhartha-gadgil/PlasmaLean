/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPeriodBalance
public import PlasmaLean.Design.CircularMovingGraphAuditPeriodPrecise
public import PlasmaLean.Design.CircularStackFredholm
public import PlasmaLean.Design.CircularBundleSolution

/-! # Eliminating the cokernel of the physical normal pressure map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
variable {i o : CurvedFace} {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
    {l p q : ℝ} {j : loopSpan K n μ}

private theorem factor {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (A : X →ₗ[ℝ] Y) (q : X →ₗ[ℝ] ℝ) (a : ∀ x, A x = 0 → q x = 0) :
    ∃ f : Y →ₗ[ℝ] ℝ, ∀ x, f (A x) = q x := by
  obtain ⟨r,hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨s,hs⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  refine ⟨q.comp (r.comp s),fun x => ?_⟩
  have h₁ : s (A x) = A.rangeRestrict x := DFunLike.congr_fun hs (A.rangeRestrict x)
  have h₂ : A (r (A.rangeRestrict x)) = A x :=
    congrArg Subtype.val (DFunLike.congr_fun hr (A.rangeRestrict x))
  change q (r (s (A x))) = q x
  rw [h₁,← sub_eq_zero,← map_sub]
  exact a _ (by rw [map_sub,h₂,sub_self])

theorem eliminate {F : (Pair × ℝ) × loopSpan K n μ → Pair}
    (a : Shape i o (shapePart F j)) (b : Detected i o 1 F j)
    (f : Pair →L[ℝ] ℝ)
    (van : ∀ y ∈ ((shapePart F j).coprod (periodPart F j)).range, f y = 0)
    (coil : ∀ z ∈ incident (circles (K:=K) (n:=n) (μ:=μ) le_rfl),
      f (incidentPart F j z) = 0) :
    f = 0 := by
  let L := shapePart F j
  let A : Pair →ₗ[ℝ] Dual ℝ L.ker := (areaPair i o 1).flip.compl₂ L.ker.subtype
  have van' (x : Pair) (hx : A x = 0) : f x = 0 := by
    obtain ⟨y,hy⟩ := (a.annihilator x).mpr fun w h =>
      DFunLike.congr_fun hx (⟨w,h⟩ : L.ker)
    exact van _ ⟨(y,0),by change L y + periodPart F j 0 = x; rw [map_zero,add_zero]; exact hy⟩
  let : FiniteDimensional ℝ L.ker := a.finite
  obtain ⟨g,hg⟩ := factor A f.toLinearMap van'
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℝ L.ker).surjective g
  have eq (y : Pair) : areaPair i o 1 x.val y = f y :=
    (DFunLike.congr_fun hx (A y)).trans (hg y)
  have zero := b x.val (by rw [show shapePart F j x.val = 0 from x.property]; rfl)
    (by rw [eq]; exact van _ ⟨(0,1),by change L 0 + periodPart F j 1 = _; rw [map_zero,zero_add]⟩)
    (fun u ok rd => (eq _).trans (coil _ (circle_incident le_rfl ok rd)))
  exact ContinuousLinearMap.ext fun y => (eq y).symm.trans (by rw [zero,map_zero]; rfl)
end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
