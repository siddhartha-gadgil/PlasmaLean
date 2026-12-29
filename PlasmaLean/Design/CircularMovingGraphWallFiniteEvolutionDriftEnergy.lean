/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWork
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDLaunch

/-! # Exact quadratic launch energy for the translating core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

def weight (φ : Space → ℝ) (D : Set Space) (μ ρ : ℝ) :=
  ∫ x in D, μ*ρ*(Real.smoothTransition (3*φ x - 1))^2

theorem kinetic_weight (D : Set Space) (μ ρ : ℝ)
    (z : ∀ x, Material.velocity P 0 x = Real.smoothTransition (3*φ x-1) • c) :
    kinetic D P μ ρ 0 = weight φ D μ ρ * ‖c‖^2 := by
  rw [kinetic,weight,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [z,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

variable {l : ℝ} {K : Set Space} {j : Jet K 0} {A M G F : Map3}
    (v : TraceVacuum l j A M G F) {σ : ℝ}

def inertia (φ : Space → ℝ) (μ ρ σ : ℝ) :=
  weight φ (core v.R v.z) μ ρ + weight φ (core v.S v.w \ core v.R v.z) μ σ

theorem initial_energy (μ ρ σ : ℝ)
    (z : ∀ x, Material.velocity P 0 x = Real.smoothTransition (3*φ x-1) • c) :
    Evolution.motionEnergy v μ ρ σ (paths P) 0 = inertia v φ μ ρ σ * ‖c‖^2 := by
  simp only [Evolution.motionEnergy,paths,kinetic_weight _ _ _ z,inertia,add_mul]

theorem launch_energy (pm : 0 < μ) (pr : 0 < ρ) (ps : 0 < σ)
    (x : Space) (hx : x ∈ core v.R v.z) (d : Cut φ (core v.R v.z) (core v.S v.w))
    (r : Regular P) (n : c ≠ 0)
    (z : ∀ x, Material.velocity P 0 x = Real.smoothTransition (3*φ x-1) • c) :
    0 < Evolution.motionEnergy v μ ρ σ (paths P) 0 ∧
      Evolution.motionEnergy v μ ρ σ (paths P) 0 = inertia v φ μ ρ σ * ‖c‖^2 := by
  have y : φ x = 1 := d.core (subset_closure hx)
  have e : Material.velocity P 0 x ≠ 0 := by
    rw [z,y,Real.smoothTransition.one_of_one_le (by norm_num),one_smul]
    exact n
  refine ⟨add_pos_of_pos_of_nonneg (kinetic_pos r v.dom.ci v.dom.oi pm pr hx e) ?_,
    initial_energy v μ ρ σ z⟩
  exact integral_nonneg fun _ => mul_nonneg (mul_pos pm ps).le (sq_nonneg _)

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
