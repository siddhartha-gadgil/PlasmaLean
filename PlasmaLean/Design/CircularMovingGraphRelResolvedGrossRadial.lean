/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedGrossSmall

/-! # Direction independence of projected speed and the angular integral -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open MaxwellGroup.Kirchhoff Real
namespace IsotropicFlux

variable {t : ℝ} {φ : Space → ℝ}

/-- Weighted speed integrated against the physical momentum measure
at one time, and its projection on a not necessarily unit normal. -/
def moment (i : Fin 4) (φ : Space → ℝ) (μ : Measure Space) :=
  ∫ p, |φ p| * ‖SI.speed i p‖ ∂μ

def projected (i : Fin 4) (φ : Space → ℝ) (μ : Measure Space) (n : Space) :=
  ∫ p, |φ p| * |⟪SI.speed i p,n⟫| ∂μ

def SymmetricWeight (φ : Space → ℝ) : Prop :=
  ∀ (e : Space ≃ₗᵢ[ℝ] Space) p, φ (e p) = φ p

theorem kinetic (i : Fin 4) : SymmetricWeight (SI.kinetic i) := by
  intro e p
  simp [SI.kinetic,Capped.labWeight,Capped.shellEnergy]

theorem rotate (x : Zone v.a c 1) (ht : t ∈ I) (i : Fin 4) (h : SymmetricWeight φ)
    (n : Space) (e : Space ≃ₗᵢ[ℝ] Space) :
    projected i φ (Gross.phase x i t) (e n) = projected i φ (Gross.phase x i t) n := by
  have k := (SI.pop_spherical x ht i e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun p => |φ p| * |⟪SI.speed i p,e n⟫|)
  have r (p : Space) : SI.speed i (e p) = e (SI.speed i p) := by
    simp [SI.speed,Capped.speedField,Capped.shellEnergy]
  simp only [h e,r,e.inner_map_map] at k
  rw [projected,projected,Gross.phase_eq _ _ ht,integral_smul_measure,
    integral_smul_measure,k]

theorem axis_law (x : Zone v.a c 1) (ht : t ∈ I) (i : Fin 4) (h : SymmetricWeight φ)
    (n : Space) :
    projected i φ (Gross.phase x i t) n =
      ‖n‖ * projected i φ (Gross.phase x i t) (Layer.axis 0) := by
  have k : ‖n‖ = ‖‖n‖ • Layer.axis 0‖ := by simp [norm_smul,unit_axis]
  have e := rotate x ht i h n (ℝ ∙ (n - ‖n‖ • Layer.axis 0))ᗮ.reflection
  rw [Submodule.reflection_sub k] at e
  rw [← e,projected,projected,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [real_inner_smul_right,abs_mul,abs_norm,mul_left_comm]

theorem average (n : Space) :
    (∫ θ : Kirchhoff.Ray, |⟪n,(θ:Space)⟫| ∂sphereLaw) = (2*π) * ‖n‖ := by
  by_cases h : n = 0
  · simp [h]
  have p := (norm_pos_iff.mpr h).ne'
  have e := Prompt.speed (n:=‖n‖⁻¹ • n) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p])
  simp only [real_inner_smul_left,abs_mul,abs_inv,abs_norm,integral_const_mul] at e
  rw [← e,mul_comm,← mul_assoc,mul_inv_cancel₀ p,one_mul]

end IsotropicFlux

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
