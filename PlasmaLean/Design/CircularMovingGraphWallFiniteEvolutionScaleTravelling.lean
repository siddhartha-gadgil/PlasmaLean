/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleDistance

/-! # Both marked magnetic tori at fixed density on an enlarged device -/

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

open Material WallVacuum

namespace Scale

open Stress

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

/-- All equations and geometric observations refer to the moving
regions and enlarged marked surfaces at physical time t. -/
structure Travelling (L ρ σ γ T e ε a : ℝ) (P : ℝ → Space ≃ₜ Space) : Prop where
  length : 0 < L
  speed : 0 < a
  solution : Solution L w.v w.H w.W pulsePermeability 512696.52288 461426.870592
    ρ σ γ (Drift.paths P) (Icc 0 T)
  energy : ∀ t ∈ Icc 0 T,
    motionEnergy L w.v pulsePermeability ρ σ (Drift.paths P) t ∈ Ico e ε
  magnetic : ∀ t ∈ Icc 0 T, MovingTransform w L P a t
  density : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (Dilation.back L ⁻¹' core w.v.R w.v.z),
    density (P t) (P t x) = 1
  translation : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (Dilation.back L ⁻¹' core w.v.R w.v.z),
    P t x = x + Drift.rise (t*a)
  outside : ∀ t ∈ Icc 0 T, EqOn (P t) id (Dilation.back L ⁻¹' core w.v.S w.v.w)ᶜ
  distance : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T,
    hausdorffDist (P t '' range (torusMap (L • w.v.R) (L • w.v.z)))
      (P s '' range (torusMap (L • w.v.R) (L • w.v.z))) =
      |t-s| * ‖Drift.rise a‖

theorem travel (h : Drift.Travelling w ρ σ γ T e (ε/L^3) a P) :
    Travelling w L ρ σ γ (L*T) (L^3*e) ε a (path pl P) := by
  have k := pulse_time pl T
  refine ⟨pl,h.speed,solution pl w.wall.wall.op.measurableSet k h.solution,?_,
    fun _ ht => moving_transform w pl (h.magnetic _ (k ht)),?_,
    fun _ ht => translate w pl (h.translation _ (k ht)),?_,?_⟩
  · intro t ht
    have z := h.energy _ (k ht)
    rw [show Drift.paths (path pl P) = paths pl (Drift.paths P) from rfl,energy_eq]
    have p := pow_pos pl 3
    exact ⟨mul_le_mul_of_nonneg_left z.1 p.le,(lt_div_iff₀' p).mp z.2⟩
  · intro t ht x hx
    rw [closure_pull pl] at hx
    rw [density_path,back_point]
    exact h.density _ (k ht) _ hx
  · intro t ht x hx
    rw [path_apply,h.outside _ (k ht) (show Dilation.back L x ∈ (core w.v.S w.v.w)ᶜ from hx),
      id_eq,id_eq,Dilation.back,smul_inv_smul₀ pl.ne']
  intro t ht s hs
  rw [sheet pl]
  exact separation pl (h.distance _ (k ht) _ (k hs))

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
