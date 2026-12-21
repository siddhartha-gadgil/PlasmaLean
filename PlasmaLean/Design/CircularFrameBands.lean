/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameColumns
public import PlasmaLean.Design.CircularFrameHol
public import PlasmaLean.Design.CircularFramePeriod

/-! # Strip bounds for the forcing and shear computed from the curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

def radiusCost (M K : ℝ) := moveCost (2*M^2) K

structure StepData (P : Angles → Angles) (X : ℂ → Angles) (q : Angles → ℂ)
    (Ω b M K γ e J R : ℝ) : Prop extends Geometry P X q Ω b M where
  periods : Periods P X q
  pk : 0 < K
  pj : 0 ≤ J
  pr : 0 < R
  dq : ∀ z : ℂ, |z.im| < b → DifferentiableAt ℂ q (X z)
  tube : ∀ z : ℂ, |z.im| < b → ∀ y ∈ Metric.closedBall (X z) R,
    DifferentiableAt ℂ P y ∧ DifferentiableAt ℂ (fderiv ℂ P) y ∧
      ‖fderiv ℂ (fderiv ℂ P) y‖ ≤ γ*J
  shear : ∀ z : ℂ, |z.im| < b → ‖torsion P X q Ω z‖ ≤ γ*K
  mean : γ/K ≤ ‖avg (torsion P X q Ω)‖
  small : ∀ z : ℂ, |z.im| < b → ‖residual P X Ω z‖ ≤ γ*e/(2*M^4)

variable {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
  {Ω b M K γ e σ J R : ℝ}

namespace StepData
variable (h : StepData P X q Ω b M K γ e J R)
include h

theorem bands :
    Band b (γ*e) (fun z => (forcing P X q Ω z).1) ∧
    Band b (γ*e) (fun z => (forcing P X q Ω z).2) ∧ Band b (γ*K) (torsion P X q Ω) := by
  have pos : 0 < M := zero_lt_one.trans_le h.one
  have bd (z : ℂ) (hz : |z.im| < b) : ‖forcing P X q Ω z‖ ≤ γ*e := by
    refine (h.forcing_bound hz).trans ((mul_le_mul_of_nonneg_left (h.small _ hz)
      (by positivity : 0 ≤ 2*M^4)).trans_eq ?_)
    field_simp
  have dp (z : ℂ) (hz : |z.im| < b) := (h.tube z hz _ (Metric.mem_closedBall_self h.pr.le)).2.1
  exact ⟨⟨fun _ hz => (h.forcing_hol h.dq hz).fst,fun z hz => (norm_fst_le _).trans (bd z hz),
    fun z => congrArg Prod.fst (h.periods.forcing_per Ω z)⟩,
    ⟨fun _ hz => (h.forcing_hol h.dq hz).snd,fun z hz => (norm_snd_le _).trans (bd z hz),
    fun z => congrArg Prod.snd (h.periods.forcing_per Ω z)⟩,
    ⟨fun _ hz => h.torsion_hol h.dq dp hz,h.shear,h.periods.torsion_per Ω⟩⟩

end StepData

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
