/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleRadial

/-! # Physical bounds over a dilated expanding or contracting pulse -/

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

open Stress Homology

variable {τ b : ℝ} (w : Device τ b) {ρ σ γ ε η a S T L e t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space}

variable {k : ℝ}

structure RadialPulse (L ρ σ S ε η k : ℝ) (P : ℝ → Space ≃ₜ Space) : Prop where
  length : 0 < L
  active : k ≠ 0
  solution : Solution L w.v w.H w.W pulsePermeability 512696.52288 461426.870592
    ρ σ (4/3) (Drift.paths P) (Icc 0 S)
  energy : ∃ e > (0:ℝ), ∀ t ∈ Icc 0 S,
    motionEnergy L w.v pulsePermeability ρ σ (Drift.paths P) t ∈ Ico e ε
  regular : Drift.OpenRegular (Dilation.back L ⁻¹' core w.v.R w.v.z)
    (Dilation.back L ⁻¹' core w.v.S w.v.w) (w.v.F ∘ Dilation.back L)
      (w.v.G ∘ Dilation.back L) P (Icc 0 S)
  magnetic : ∀ t ∈ Icc 0 S, RadialTransform w L P k t
  scale : ∀ t ∈ Icc 0 S, 1/2 ≤ Homology.a k t
  dilation : ∀ t ∈ Icc 0 S, ∀ x ∈ closure (Dilation.back L ⁻¹' core w.v.R w.v.z),
    let r := Homology.a k t
    P t x = r • x ∧ density (P t) (P t x) = r⁻¹ ^ 3 ∧
      pushField (P t) (w.v.F ∘ Dilation.back L) (P t x) = r⁻¹ ^ 2 • w.v.F (Dilation.back L x)
  outside : ∀ t ∈ Icc 0 S, EqOn (P t) id (Dilation.back L ⁻¹' core w.v.S w.v.w)ᶜ
  volume_eq : ∀ t ∈ Icc 0 S, volume.real (P t '' (Dilation.back L ⁻¹' core w.v.R w.v.z)) =
    Homology.a k t ^ 3 * volume.real (Dilation.back L ⁻¹' core w.v.R w.v.z)
  distinct : ∀ t ∈ Icc 0 S, ∀ s ∈ Icc 0 S, t ≠ s →
    volume.real (P t '' (Dilation.back L ⁻¹' core w.v.R w.v.z)) ≠
    volume.real (P s '' (Dilation.back L ⁻¹' core w.v.R w.v.z))
  material : Homology.RestBound (Dilation.back L ⁻¹' core w.v.R w.v.z)
    (Dilation.back L ⁻¹' core w.v.S w.v.w) (w.v.F ∘ Dilation.back L)
    (w.v.G ∘ Dilation.back L) P (Icc 0 S) η

theorem rest_radial (h : Homology.Pulse w ρ σ T ε (η/(1+L)) k P)
    (pη : 0 < η) :
    Homology.RestBound (Dilation.back L ⁻¹' core w.v.R w.v.z)
      (Dilation.back L ⁻¹' core w.v.S w.v.w) (w.v.F ∘ Dilation.back L)
      (w.v.G ∘ Dilation.back L) (path pl P) (Icc 0 (L*T)) η := by
  have m := pulse_time pl T
  have e := h.material
  have q : η/(1+L) < η := div_lt_self pη (by linarith)
  constructor
  · intro t ht x
    rw [velocity_eq]
    exact (e.speed _ (m ht) _).trans q
  · intro t ht x
    rw [shift_size]
    have r := (lt_div_iff₀' (by positivity : 0 < 1+L)).mp (e.displacement _ (m ht) (Dilation.back L x))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _)) r
  · intro t ht x
    rw [density_path,back_point]
    exact (e.density _ (m ht) _).trans q
  · intro t ht x hx
    rw [closure_pull pl] at hx
    rw [push_path,back_point]
    exact (e.core _ (m ht) _ hx).trans q
  intro t ht x hx
  rw [← preimage_sdiff,closure_pull pl] at hx
  rw [push_path,back_point]
  exact (e.magnetic _ (m ht) _ hx).trans q

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
