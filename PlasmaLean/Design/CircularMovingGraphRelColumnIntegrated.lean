/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConfinedActual
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeChainTest

/-! # Integration in the centers of a family of time traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T : ℝ}
variable {J : Type} [TopologicalSpace J] [MeasureSpace J] [BorelSpace J] [T2Space J] [IsLocallyFiniteMeasure (volume : Measure J)]
    [SFinite (volume : Measure J)] {g : ℝ → J → ℝ} {K : Set J}

/-- Integrate the centerwise identities. The time representative for any
one center need not be a representative at any other center. -/
structure Integrated (T : ℝ) (g : ℝ → J → ℝ) (v : J → ℝ) : Prop where
  start : Integrable v
  time : IntegrableOn (fun t => ∫ x, g t x) (Ioc 0 T)
  law : (∫ t in Ioc 0 T, ∫ x, g t x) = -(∫ x, v x)

theorem Confined.integrate (a : Confined T g) (k : IsCompact K)
    (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, g t x = 0) {v : J → ℝ}
    (law : ∀ x, (∫ t in Ioc 0 T, g t x) = -v x) : Integrated T g v := by
  have h := a.joint k off
  have e : (fun x => ∫ t in Ioc 0 T, g t x) = -v := funext law
  have i : Integrable (fun x => ∫ t in Ioc 0 T, g t x) := h.integral_prod_right
  rw [e] at i
  refine ⟨integrable_neg_iff.mp i,h.integral_prod_left,?_⟩
  rw [integral_integral_swap h]
  simp_rw [law,integral_neg]

variable {f : ℝ → J → ℝ} {u χ : J → ℝ} {ψ : ℝ → ℝ}

def squareTime (f g : ℝ → J → ℝ) (ψ : ℝ → ℝ) (χ : J → ℝ) (t : ℝ) (x : J) :=
  χ x * (deriv ψ t * (f t x)^2 + ψ t * (2 * f t x * g t x))

theorem integrated_square (a : Confined T f) (b : Confined T g)
    (p : ContDiff ℝ 1 ψ) (e : ψ T = 0) (c : Continuous χ) (k : HasCompactSupport χ)
    (l : ∀ x, χ x ≠ 0 → Trace T (u x) (fun t => f t x) (fun t => g t x)) :
    Integrated T (squareTime f g ψ χ) (fun x => χ x * (ψ 0 * (u x)^2)) := by
  have h : Confined T (squareTime f g ψ χ) :=
    (Confined.spatial c).mul (((Confined.temporal (p.continuous_deriv le_rfl)).mul
      (a.pow 2)).add ((Confined.temporal p.continuous).mul
        ((((Confined.spatial continuous_const).mul a).mul b))))
  apply h.integrate k.isCompact
  · intro t _ x hx
    simp [squareTime,image_eq_zero_of_notMem_tsupport hx]
  intro x
  by_cases r : χ x = 0
  · simp [squareTime,r]
  unfold squareTime
  rw [integral_const_mul,((l x r).square p e).2,mul_neg]

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
