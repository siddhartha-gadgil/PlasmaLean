/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitWeight

/-! # Energy-weighted SI angular and velocity averages -/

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

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace SurfaceExit

theorem moment_integrable (x : Zone v.a c 1) (i : Fin 4) {φ : Space → ℝ} (c : Continuous φ) :
    IntegrableOn (fun t => IsotropicFlux.moment i φ (Gross.phase x i t)) I := by
  let f := fun z : ℝ × Space => Gross.density x i z * (|φ z.2| * ‖SI.speed i z.2‖)
  have k : Integrable f volume := ((Gross.density_cont x i).mul
    ((c.abs.comp continuous_snd).mul ((SI.speed_smooth i).continuous.comp continuous_snd).norm)).integrable_of_hasCompactSupport
      (Gross.density_support x i).mul_right
  rw [Measure.volume_eq_prod] at k
  apply Integrable.congr k.integral_prod_left.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have h : Continuous (fun p : Space => Gross.density x i (t,p)) :=
    (Gross.density_cont x i).comp (continuous_const.prodMk continuous_id)
  rw [IsotropicFlux.moment,Gross.phase,integral_withDensity_eq_integral_toReal_smul
    h.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [f,ENNReal.toReal_ofReal (Gross.density_nonneg x i ht p),smul_eq_mul]


theorem projected (x : Zone v.a c 1) {t : ℝ} (ht : t ∈ I) (i : Fin 4)
    (V : Space) {φ : Space → ℝ} (c : Continuous φ) (h : IsotropicFlux.SymmetricWeight φ) :
    (∫ p, |φ p| * max ⟪SI.speed i p,V⟫ 0 ∂Gross.phase x i t) =
      ‖V‖ * (IsotropicFlux.moment i φ (Gross.phase x i t) / 4) := by
  have q := IsotropicFlux.mean_projection x ht i c h V
  have e := oneWay_equal (x:=x) ht i (IsotropicFlux.even h) 1 V
  simp only [oneWay,one_mul,neg_one_mul] at e
  have f : Continuous (fun p => ⟪SI.speed i p,V⟫) :=
    (SI.speed_smooth i).continuous.inner continuous_const
  have u := phase_integrable (x:=x) ht i (c.abs.mul (f.max (continuous_const (y:=0))))
  have j := phase_integrable (x:=x) ht i (c.abs.mul (f.neg.max (continuous_const (y:=0))))
  have a := integral_add u j
  simp only [Pi.neg_apply,Pi.mul_apply,← mul_add,max_zero_add_max_neg_zero_eq_abs_self] at a
  unfold IsotropicFlux.projected at q
  linarith only [a,q,e]

theorem expected_heat (x : Zone v.a c 1) {t : ℝ} (ht : t ∈ I) (i : Fin 4)
    (f : Space → ℝ) (z : Space) :
    (∫⁻ p, weighted i f (t,z,p) ∂Gross.phase x i t) =
      ‖fderiv ℝ f z‖ₑ * ENNReal.ofReal
        (IsotropicFlux.moment i (SI.kinetic i) (Gross.phase x i t) / 4) := by
  have m : Continuous (fun p => |SI.kinetic i p| * max ⟪SI.speed i p,-gradient f z⟫ 0) :=
    (SI.smooth i).continuous.abs.mul (((SI.speed_smooth i).continuous.inner (𝕜:=ℝ)
      (continuous_const (y:=-gradient f z))).max continuous_const)
  have j := phase_integrable (x:=x) ht i m
  have l := ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (le_max_right _ _))
  rw [projected x ht i _ (SI.smooth i).continuous (IsotropicFlux.kinetic i),
    ENNReal.ofReal_mul (norm_nonneg _)] at l
  simpa [weighted,SurfaceExit.charge,cost_eq,gradient,
    ENNReal.ofReal_mul (kinetic_nonneg i _),abs_of_nonneg (kinetic_nonneg i _)] using l.symm

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
