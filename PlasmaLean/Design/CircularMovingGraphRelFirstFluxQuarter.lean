/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSphere

/-! # The exact one-quarter factor for a spherical momentum measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open MaxwellGroup.Kirchhoff

variable {μ : Measure Space} {w : Space → ℝ} {m : ℝ} {n : Space}

def Radial (w : Space → ℝ) := ∀ (e : Space ≃ₗᵢ[ℝ] Space) x, w (e x) = w x

def half (μ : Measure Space) (m : ℝ) (w : Space → ℝ) (n : Space) :=
  ∫ x, w x * outward n (Profile.speedVector m x) ∂μ

theorem half_rotate (s : Spherical μ) (r : Radial w) (m : ℝ)
    (e : Space ≃ₗᵢ[ℝ] Space) (n : Space) :
    half μ m w (e n) = half μ m w n := by
  have h := (s e).integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => w x * outward (e n) (Profile.speedVector m x))
  simp only [r e,speed_rotate,outward,e.inner_map_map] at h
  exact h.symm

theorem half_unit (s : Spherical μ) (r : Radial w) (m : ℝ)
    {v : Space} (p : ‖n‖ = ‖v‖) : half μ m w n = half μ m w v := by
  have h := half_rotate s r m (ℝ ∙ (n-v))ᗮ.reflection n
  rw [Submodule.reflection_sub p] at h
  exact h.symm

theorem quarter [IsFiniteMeasure μ] (s : Spherical μ) (r : Radial w)
    (j : Measurable w) (h : Integrable (fun x => w x * speed m x) μ)
    (p : ‖n‖ = 1) :
    half μ m w n = (∫ x, w x * speed m x ∂μ)/4 := by
  let f := fun θ : Ray => fun x => w x * outward θ (Profile.speedVector m x)
  have i : Integrable (Function.uncurry f) (sphereLaw.prod μ) := by
    apply (h.norm.comp_snd sphereLaw).mono'
    · apply Measurable.aestronglyMeasurable
      unfold f Function.uncurry outward Profile.speedVector shellK
      fun_prop
    filter_upwards with z
    change ‖w z.2 * outward z.1 (Profile.speedVector m z.2)‖ ≤
      ‖w z.2 * speed m z.2‖
    rw [norm_mul,norm_mul,Real.norm_of_nonneg
        (show 0 ≤ outward z.1 (Profile.speedVector m z.2) from le_max_right _ _),
      Real.norm_of_nonneg (show 0 ≤ speed m z.2 from norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (outward_le (by simp) _) (norm_nonneg _)
  have a : (∫ θ : Ray, (∫ x, f θ x ∂μ) ∂sphereLaw) =
      ∫ _θ : Ray, half μ m w n ∂sphereLaw :=
    integral_congr_ae (ae_of_all _ fun _ => half_unit s r m (by simp [p]))
  rw [integral_integral_swap i,integral_const,Prompt.sphere_area,smul_eq_mul] at a
  dsimp only [f] at a
  simp only [integral_const_mul,sphere_speed] at a
  have b : (∫ x, w x * (π * ‖Profile.speedVector m x‖) ∂μ) =
      π * ∫ x, w x * speed m x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  rw [b] at a
  apply (mul_left_cancel₀ Real.pi_pos.ne')
  linarith only [a]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
