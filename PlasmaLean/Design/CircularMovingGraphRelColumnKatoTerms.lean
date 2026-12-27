/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoInitial
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyError

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T R : ℝ} {χ H U J Q : ℝ → Y → ℝ} {K : Set Y} {ν : Y → ℝ}
    {V : ℝ → Y → Y} {C : ℝ → Fin 3 → Y → ℝ}

def acting (H : ℝ → Y → ℝ) (V : ℝ → Y → Y) (t : ℝ) (x : Y) :=
  fderiv ℝ (H t) x (V t x)

theorem action (v : Confined T V) (h : ContDiff ℝ 1 (Function.uncurry H)) :
    Confined T (acting H V) := by
  have w : Continuous (Function.uncurry (fun t x => fderiv ℝ (H t) x)) := by
    have a : Function.uncurry (fun t x => fderiv ℝ (H t) x) =
        fun z => (fderiv ℝ (Function.uncurry H) z).comp (ContinuousLinearMap.inr ℝ ℝ Y) := by
      funext z
      have g : HasFDerivAt (fun x => (z.1,x)) (ContinuousLinearMap.inr ℝ ℝ Y) z.2 :=
        (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id _)
      exact ((h.differentiable one_ne_zero (z.1,z.2)).hasFDerivAt.comp z.2 g).fderiv
    rw [a]
    exact (h.continuous_fderiv one_ne_zero).clm_comp continuous_const
  exact ((confined w).pair v).through
    (show Continuous (fun z : (Y →L[ℝ] ℝ) × Y => z.1 z.2) by fun_prop)

def lhs (R : ℝ) (χ H U : ℝ → Y → ℝ) (V : ℝ → Y → Y) (t : ℝ) (x : Y) :=
  -(phi R (U t x-H t x) * (dt χ t x + acting χ V t x))

def rhs (R : ℝ) (χ H Q : ℝ → Y → ℝ) (ν : Y → ℝ)
    (V : ℝ → Y → Y) (C : ℝ → Fin 3 → Y → ℝ) (t : ℝ) :=
  cost R (χ t) (H t) (fun x => Q t x - dt H t x) ν (V t) (C t)

theorem cl (v : Confined T V) (h : ContDiff ℝ 1 (Function.uncurry H))
    (p : 0 < R) (u : Confined T U) (c : Probe T K χ) :
    Confined T (lhs R χ H U V) :=
  ((((u.sub (confined h.continuous)).through (phi_one p).continuous).mul
    ((confined (dt_cont c.smooth)).add (action v c.smooth)))).through continuous_neg

theorem cr (v : Confined T V) (h : ContDiff ℝ 1 (Function.uncurry H))
    (R : ℝ) (q : Confined T Q) (c : Probe T K χ)
    (g : ∀ j, Confined T (fun t => C t j)) (w : Continuous (fun x => (ν x)⁻¹)) :
    Confined T (rhs R χ H Q ν V C) := by
  have d := ((q.sub (confined (dt_cont h))).sub (action v h)).through continuous_abs
  have f := Confined.sum Finset.univ (fun j => ((g j).pow 2).mul (Confined.spatial w))
  unfold rhs cost
  simp_rw [div_eq_mul_inv]
  exact (confined c.smooth.continuous).mul (d.add ((Confined.spatial continuous_const).mul f))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
