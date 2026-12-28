/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionSupport

/-! # An obstruction to time-independent isotropic stress after release -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V G W Ψ C₁)

variable {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0:ℝ) 10) (ht₁ : t₁ ∈ Icc (0:ℝ) 10) (lt : t₀ < t₁)
    (mh : Measurable H) (he : 0 < ε) (pl : 0 < Λ) (sg : ∀ D, Sample.Singular D rate)

include wall ht₀ ht₁ lt mh he pl sg

/-- No charged tensor can keep even one directional stress bounded below
on the initial closed plasma region and have its full row vanish outside.
The field and all source and reaction rates may evolve through the interval. -/
theorem no_charged_floor (X : Space) {δ : ℝ} (p : 0 < δ) :
    ¬ (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W),
      (Dilation.back (SI.light*Λ) z ∈ closure (core v.S v.w) → δ ≤ r.stressSI t X X z) ∧
      (Dilation.back (SI.light*Λ) z ∉ closure (core v.S v.w) →
        ∀ Y, r.stressSI t X Y z = 0)) := by
  intro h
  have op := wall.wall.op.preimage
    (show Continuous (Dilation.back (SI.light*Λ)) by unfold Dilation.back; fun_prop)
  obtain ⟨M,ρ,S,J,κ,b,pκ,e⟩ := momentum_balance r wall.wall.op mh he sg X
  obtain ⟨d,m,s,_⟩ := occupied wall (mul_pos light_pos pl)
  apply no_floor (X:=X) op d m s b ht₀ ht₁ lt (mul_pos pκ p)
  filter_upwards [h] with t a
  filter_upwards [a] with z j
  constructor
  · intro u
    rw [e]
    exact mul_le_mul_of_nonneg_left (j.1 u) pκ.le
  intro u
  suffices q : ⟪J t z,J t z⟫ = 0 from inner_self_eq_zero.mp q
  rw [e,j.2 u,mul_zero]

/-- Equality to the stepped isotropic pressure tensor cannot hold through
any positive subinterval. This does not require a stationary magnetic field. -/
theorem no_stepped_tensor :
    ¬ (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' W), ∀ X Y,
        r.stressSI t X Y z = equilibriumStress v (SI.light*Λ) X Y z) := by
  intro h
  obtain ⟨X,f,_⟩ := transverse 0 (show (0:ℝ) < 1 by norm_num)
  apply no_charged_floor r wall ht₀ ht₁ lt mh he pl sg X
    (show (0:ℝ) < 461426.870592 by norm_num)
  filter_upwards [h] with t a
  filter_upwards [a,ae_restrict_of_ae (occupied wall (mul_pos light_pos pl)).2.2.2] with z e q
  constructor
  · intro m
    rw [e,equilibriumStress,real_inner_self_eq_norm_sq,f,one_pow,mul_one]
    exact q.1 m
  intro m Y
  rw [e,equilibriumStress,q.2 m,zero_mul]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
