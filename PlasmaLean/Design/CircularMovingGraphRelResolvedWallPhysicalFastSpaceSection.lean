/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpacePath

/-! # Exact conversion of constant spatial sections to momentum norms -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast
variable {Y Z : Pulse.Exterior.Profile} {U V : ℝ → Cell}
    {f g : Species.Momentum → ℝ} {s t ρ : ℝ} {z z' : Space}
    {A : Set Space} {ψ : Weight}

theorem section_norm (j : Test χ) (k : Test ψ)
    (m : MeasurableSet A) (u : A.Nonempty)
    (l : ∀ z ∈ A, ∀ y, eval χ t (z, y) = f y)
    (r : ∀ z ∈ A, ∀ y, eval ψ t (z, y) = g y) :
    ENNReal.ofReal ‖regionalMask m (curve j t) - regionalMask m (curve k t)‖ =
      boxFactor A * eLpNorm (f - g) 2 Species.μ := by
  obtain ⟨z,v⟩ := u
  have c : Measurable (f - g) := by
    rw [show f = (eval χ t) ∘ (fun y => (z, y)) from (funext (l _ v)).symm,
      show g = (eval ψ t) ∘ (fun y => (z, y)) from (funext (r _ v)).symm]
    exact (((j.eval_cont t).sub (k.eval_cont t)).comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [← lift_norm m c,Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (regionalMask m (curve j t)) (regionalMask m (curve k t)),
    regionalMask_ae m (curve_ae j t),regionalMask_ae m (curve_ae k t)] with w i e b
  rw [i,Pi.sub_apply,e,b]
  by_cases a : w ∈ onException A
  · rw [indicator_of_mem a,indicator_of_mem a,indicator_of_mem a]
    exact congrArg₂ (· - ·) (l w.1 a w.2) (r w.1 a w.2)
  simp [a]

theorem cancel_section {X X' : RelJump.Square} {D : Set Space}
    (p : 0 < volume D) (e : volume D ≠ ⊤)
    (l : ENNReal.ofReal ‖X‖ = boxFactor D * eLpNorm f 2 Species.μ)
    (r : ENNReal.ofReal ‖X'‖ = boxFactor D * eLpNorm g 2 Species.μ)
    (j : ‖X‖ ≤ ‖X'‖ * K) :
    eLpNorm f 2 Species.μ ≤ eLpNorm g 2 Species.μ * ENNReal.ofReal K := by
  have a : 0 < boxFactor D := ENNReal.rpow_pos_of_nonneg p ENNReal.toReal_nonneg
  have u : boxFactor D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg e
  rw [← ENNReal.mul_le_mul_iff_right a.ne' u,← mul_assoc,← l,← r,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal j

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
