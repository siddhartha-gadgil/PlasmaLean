/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticHarmonic

/-! # Magnetic field on the common protected ball in SI coordinates -/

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
open scoped ContDiff ENNReal

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

variable {κ : ℝ≥0} {ρ : ℝ}

/-- The physical image of the ball used for population control. -/
def axisBall (ρ Λ : ℝ) : Set Space :=
  Dilation.back (SI.light*Λ) ⁻¹' ball (circle 0) (ρ/2)

/-- A closed reference ball stays clear of all fronts at large scales. -/
theorem Shape.protected_ball (d : Device τ b) (pρ : 0 < ρ)
    (sh : Shape κ ρ d.v d.H) :
    ∀ᶠ Λ : ℝ in atTop, axisBall ρ Λ ⊆ quietCore d.v (SI.light*Λ) := by
  have b := sh.inner_ball d.wall pρ
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [scales.eventually (deep d.v (isCompact_closedBall _ _) b (SI.light*23))]
    with Λ e z hz
  have hz' : Dilation.back (SI.light*Λ) z ∈ ball (circle 0) (ρ/2) := hz
  have k := ball_subset_closedBall hz'
  exact ⟨b k,e k⟩

/-- Dilation multiplies the reference integral by the volume factor. -/
theorem integral_pullback (f : Space → ℝ) (S : Set Space) {a : ℝ} (pa : 0 < a) :
    ∫ z in Dilation.back a ⁻¹' S, f (Dilation.back a z) =
      a^3 * ∫ y in S, f y := by
  have e := Measure.setIntegral_comp_smul volume f (Dilation.back a ⁻¹' S)
    (inv_ne_zero pa.ne')
  have im : (fun z : Space => a⁻¹ • z) '' (Dilation.back a ⁻¹' S) = S :=
    image_preimage_eq _ (show Function.Surjective (Dilation.back a) from fun z =>
      ⟨a • z,inv_smul_smul₀ pa.ne' z⟩)
  rw [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,inv_pow,inv_inv,
    abs_of_pos (pow_pos pa 3),smul_eq_mul] at e
  change _ = a^3 * ∫ y in (fun z : Space => a⁻¹ • z) '' (Dilation.back a ⁻¹' S), f y at e
  rw [im] at e
  exact e

/-- Exact magnetic energy integral on the physical image of any
measurable reference set contained in the protected region. -/
theorem squared_field_dilation
    (run : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    (pl : 0 < Λ) (h : run.Undisturbed)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) {S : Set Space} (meas : MeasurableSet S)
    (quiet : Dilation.back (SI.light*Λ) ⁻¹' S ⊆ quietCore d.v (SI.light*Λ)) :
    ∫ z in Dilation.back (SI.light*Λ) ⁻¹' S, ‖run.system.B t z‖^2 =
      (SI.light*Λ)^3 * ((magneticUnit ε)^2 * ∫ z in S, ‖d.v.field d.H z‖^2) := by
  have m := meas.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop).measurable
  rw [← integral_const_mul,← integral_pullback _ _ (mul_pos light_pos pl)]
  refine setIntegral_congr_fun m ?_
  intro z hz
  dsimp only
  rw [(h.2 t ht z (quiet hz).2).2,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
