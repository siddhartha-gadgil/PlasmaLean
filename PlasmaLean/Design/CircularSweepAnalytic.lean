/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepLaunch
public import PlasmaLean.Design.CircularSweepPositive
public import PlasmaLean.Design.CircularSweepRadius
public import PlasmaLean.Design.CircularSweepRelabel

/-! # Analytic torus maps and regular trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {B : Space → Space} {V : Set Space} {Z : ℝ → Plane} {α : ℝ}

theorem Sweep.analytic_torus {U : Plane → ℝ → Plane} (h : Sweep U Z α B) (k : ℤ) :
    AnalyticOnNhd ℝ (torusMap (fun x t => 1+(suspend U Z α (k*t-x) t).1)
      (fun x t => (suspend U Z α (k*t-x) t).2)) univ := by
  let Y := fun v : ℝ × ℝ => suspend U Z α (k*v.2-v.1) v.2
  have sy : ContDiff ℝ ⊤ Y :=
    (show ContDiff ℝ ⊤ (Function.uncurry (suspend U Z α)) from
      contDiff_iff_contDiffAt.mpr (fun z => (h.analytic z (mem_univ _)).contDiffAt)).comp
      (f := fun v : ℝ × ℝ => (k*v.2-v.1,v.2)) (by fun_prop)
  intro v _
  apply ContDiffAt.analyticAt
  apply ContDiff.contDiffAt
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [torusMap,cylPoint,Y] using
      ((contDiff_const (c := (1:ℝ))).add sy.fst).mul (contDiff_cos.comp contDiff_snd)
  · simpa [torusMap,cylPoint,Y] using
      ((contDiff_const (c := (1:ℝ))).add sy.fst).mul (contDiff_sin.comp contDiff_snd)
  · simpa [torusMap,cylPoint,Y] using sy.snd

theorem sweep_properties (vac : VacuumField V B)
    (tr : ∀ x, Travels V B (2*π) (Z x)) (pos : ∀ x, 0 < 1+(Z x).1) :
    let Y := suspend (track B) Z α
    (∀ x φ, 0 < 1+(Y x φ).1) ∧ (∀ x φ, point (φ,Y x φ) ∈ V) ∧
    ∀ x φ, 0 < angular φ (B (point (φ,Y x φ))) := by
  intro Y
  have go (x φ : ℝ) : point (φ,Y x φ) ∈ V ∧ 0 < angular φ (B (point (φ,Y x φ))) := by
    have per : Function.Periodic (fun t => point (t,Y x φ) ∈ V ∧
        0 < angular t (B (point (t,Y x φ)))) (2*π) := by
      intro t
      simp only [point,position,circle,angular,sin_add_two_pi,cos_add_two_pi]
    rw [← per.sub_zsmul_eq (toIcoDiv two_pi_pos 0 φ)]
    exact (track_solution vac (tr (x-turnAngle φ*α)) _ (Ioo_subset_Icc_self (turn_open φ))).2
  refine ⟨?_,fun x φ => (go x φ).1,fun x φ => (go x φ).2⟩
  intro x φ
  let t := x-turnAngle φ*α
  exact sweep_positive vac (track_solution vac (tr t))
    (by rw [(track_path vac (tr t)).1]; exact pos t) _ (turn_mem φ)

end Persist

end PlasmaLean.Circular.Construction.Flow
