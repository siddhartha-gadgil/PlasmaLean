/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalFull

/-! # Restricting derivatives of the full residual to shape, period and circular currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit
open Stress Fields.CylAlgebra TraceProduct ShapeAudit CircleAudit
open scoped Classical

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}
variable [CompactSpace ↥K] {n : ℕ} {μ l p q : ℝ} {j : loopSpan K n μ}

variable {v : Values i o j} {d : Data i o (restrictJet K n μ j)}

theorem Shared.pressure (s : Shared v d l) (p q : ℝ) :
    v.physical l p q = d.pressure l μ p q ∘ embed K n μ := by
  funext w
  simp only [Values.physical,Values.pressure,Function.comp_apply,Data.pressure,TraceProduct.residual,
    s.a w,s.b w,s.c w,s.e w]

theorem Shared.derivative (s : Shared v d l) (p q : ℝ) :
    fderiv ℝ (v.physical l p q) (0,j) =
      (fderiv ℝ (d.pressure l μ p q) (0,restrictJet K n μ j)).comp (embed K n μ) := by
  rw [s.pressure p q]
  have c : DifferentiableAt ℝ (d.pressure l μ p q) (embed K n μ (0,j)) :=
    (d.smooth l μ p q).differentiableAt one_ne_zero
  have t := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := (Pair × ℝ) × loopSpan K n μ) (F := Parameter K)
    (x := (0,j)) (embed K n μ)
  exact (c.hasFDerivAt.comp (0,j) t).fderiv

theorem Shared.shape (s : Shared v d l) (p q : ℝ) :
    shapePart (v.physical l p q) j =
      shapePart (d.pressure l μ p q) (restrictJet K n μ j) := by
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ (v.physical l p q) (0,j) ((x,0),0) = _
  rw [s.derivative]
  have e : embed K n μ ((x,0),0) = ((x,0),0) :=
    Prod.ext rfl (map_zero (restrictJet K n μ))
  rw [ContinuousLinearMap.comp_apply,e]
  rfl

theorem Shared.period (s : Shared v d l) (p q : ℝ) :
    periodPart (v.physical l p q) j =
      periodPart (d.pressure l μ p q) (restrictJet K n μ j) := by
  apply ContinuousLinearMap.ext
  intro x
  change fderiv ℝ (v.physical l p q) (0,j) ((0,x),0) = _
  rw [s.derivative]
  have e : embed K n μ ((0,x),0) = ((0,x),0) :=
    Prod.ext rfl (map_zero (restrictJet K n μ))
  rw [ContinuousLinearMap.comp_apply,e]
  rfl

theorem Shared.incident (s : Shared v d l) (p q : ℝ) (w : loopSpan K n μ) :
    incidentPart (v.physical l p q) j w =
      incidentPart (d.pressure l μ p q) (restrictJet K n μ j) (restrictJet K n μ w) := by
  change fderiv ℝ (v.physical l p q) (0,j) (0,w) = _
  rw [s.derivative]
  rfl

def Detect (i o : CurvedFace) (μ : ℝ) (F : Parameter K → Pair) (h : X K) :=
  ∀ x : Pair, (shapePart F h x).2 = 0 →
    areaPair i o 1 x (periodPart F h 1) = 0 →
    (∀ W : X K, W.val ∈ units K μ → areaPair i o 1 x (incidentPart F h W) = 0) → x = 0

theorem unit_mem {c : ℝ → Space} (ok : LoopOK K c) (rd : Round c) :
    (restrictJet K n μ (ShapeAudit.unit μ n ok)).val ∈ units K μ := by
  obtain ⟨s,v⟩ := filament_vacuum (γ := fun _ : Fin 1 => c) μ (fun _ => 1) (fun _ => ok)
  simp only [Fin.sum_univ_one] at v
  exact ⟨c,ok,rd,fun y => jetValue_vacuum v s n y⟩

theorem Shared.detect (s : Shared v d l)
    (a : Detected i o 1 (v.physical l p q) j) :
    Detect i o μ (d.pressure l μ p q) (restrictJet K n μ j) := by
  intro x hx per van
  apply a x
  · rwa [s.shape]
  · rwa [s.period]
  intro c ok rd
  rw [s.incident]
  exact van _ (unit_mem ok rd)

end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
