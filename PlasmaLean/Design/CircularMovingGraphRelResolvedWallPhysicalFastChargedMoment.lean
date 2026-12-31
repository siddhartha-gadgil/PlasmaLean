/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedBirth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetAverage

/-! # Momentum observations of a phase-space error in the spatial L² norm -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged
variable {g : Species.Momentum → ℝ} {D : Species.Phase → ℝ}

theorem section_le {f : Species.Momentum → ℝ} (i : MemLp f 2 Species.μ) (j : MemLp g 2 Species.μ) :
    (∫ p, f p * g p ∂Species.μ)^2 ≤
      (∫ p, f p^2 ∂Species.μ) * (∫ p, g p^2 ∂Species.μ) := by
  have w : ‖∫ p, f p * g p ∂Species.μ‖ ≤ ∫ p, ‖f p‖ * ‖g p‖ ∂Species.μ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (μ:=Species.μ) (fun p => f p*g p)
  have t := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Species.μ)
    Real.HolderConjugate.two_two (f := fun p => ‖f p‖) (g := fun p => ‖g p‖)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa using! i.norm) (by simpa using! j.norm)
  rw [Real.norm_eq_abs] at w
  have z := pow_le_pow_left₀ (abs_nonneg _) (w.trans t) 2
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at z
  rwa [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at z

def moment (D : Species.Phase → ℝ) (g : Species.Momentum → ℝ) (x : Space) :=
  ∫ p, D (x,p) * g p ∂Species.μ

theorem moment_bound (d : Bound D η) (j : MemLp g 2 Species.μ) :
    MemLp (moment D g) 2 volume ∧
    (∫ x, (moment D g x)^2) ≤ η^2 * ∫ p, g p^2 ∂Species.μ := by
  have m : AEStronglyMeasurable (moment D g) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (f:=fun z : Species.Phase => D z * g z.2)
      (d.mem.aestronglyMeasurable.mul (j.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))
  have i := d.mem.integrable_sq.integral_prod_left.mul_const (∫ p, g p^2 ∂Species.μ)
  have b : ∀ᵐ x, (moment D g x)^2 ≤
      (∫ p, D (x,p)^2 ∂Species.μ) * ∫ p, g p^2 ∂Species.μ :=
    (Onset.sections d.mem).mono fun _ h => section_le h j
  have k : Integrable (fun x => (moment D g x)^2) volume := by
    apply i.mono' (m.pow _)
    filter_upwards [b] with x h
    rwa [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq m).mpr k,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right d.integral
    (integral_nonneg fun _ => sq_nonneg (g _)))
  rw [Species.ν,integral_prod _ d.mem.integrable_sq,← integral_mul_const]
  exact integral_mono_ae k i b

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
