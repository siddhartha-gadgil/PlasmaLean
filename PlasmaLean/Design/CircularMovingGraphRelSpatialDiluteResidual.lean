/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteGradient
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteIntegrable

/-! # Weak momentum residual on arbitrary tests in the physical vessel -/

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



open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness PhotonCost Device


open Device.LaunchSI

/-- The normalization uses the physical length cubed and the reduced
pressure unit. The admissible tests need no rescaling of their gradients. -/
def Residual (a : ℝ)
    (r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)
    (η : ℝ) : Prop :=
  let W := DiluteMaxwell.vessel a Λ d.W
  ∀ t ∈ Icc (0:ℝ) (a^2*10), ∀ X : Space, ‖X‖ ≤ 1 → ∀ ψ : Space → ℝ,
    ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
    (∀ z, ‖_root_.gradient ψ z‖ ≤ 1) →
      IntegrableOn (fun z => physicalFlux r t X (_root_.gradient ψ z) z) W ∧
      ‖∫ z in W, physicalFlux r t X (_root_.gradient ψ z) z‖ / (LaunchSI.size a Λ)^3 ≤ η/a^2

theorem residual (pa : 0 < a) (pl : 0 < Λ) (h : r.WeakForce F) :
    Residual a r (F/(SI.light*Λ)) := by
  unfold Residual
  intro W t ht X hx ψ c k s b
  let D := region (SI.light*Λ) d.W
  have pk := sq_pos_of_pos pa
  have pd := mul_pos light_pos pl
  obtain ⟨g,i,y,u⟩ := compressor (W:=D) pk c k s b
  obtain ⟨o,j⟩ := h _ (clock_time pk ht) _ hx _ g i y u
  let v : Space → ℝ := fun z => r.fluxSI (t/a^2) X
    (_root_.gradient (compress (a^2) ψ) z) z
  have m : MeasurableSet D := d.wall.wall.op.measurableSet.preimage (back_meas _)
  have e : (fun z => physicalFlux r t X (_root_.gradient ψ z) z) =
      (fun z => (a^2)⁻¹ * v (back (a^2) z)) := by
    funext z
    simp only [v,physical_flux_eq,compress_gradient pk c,back,smul_inv_smul₀ pk.ne']
  rw [e]
  refine ⟨int_back pk m o,?_⟩
  change ‖∫ z in region (a^2) D, (a^2)⁻¹ * v (back (a^2) z)‖ / _ ≤ _
  rw [integral_const_mul,spatial pk m v,smul_eq_mul,norm_mul,norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr pk.le),Real.norm_of_nonneg (pow_nonneg pk.le _)]
  have w := div_le_div_of_nonneg_right j pk.le
  change _ ≤ F/(SI.light*Λ)/a^2
  change ‖∫ z in D, v z‖ / (SI.light*Λ)^3 / a^2 ≤ _ at w
  refine le_trans (le_of_eq ?_) w
  unfold LaunchSI.size
  field_simp

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
