/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathRadialLimit

/-! # Exact evolution of momentum magnitude even under angular diffusion -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- The norm of momentum follows a deterministic absolutely continuous
balance on every observed trajectory, even when the angular motion is
diffusive with a singular rate. -/
structure Magnitude (y : SI.System W) (i : Fin 4) (z : Book) : Prop where
  absolute : AbsolutelyContinuousOnInterval (fun t => ‖particleMomentum z t‖)
    (z first).1 (z last).1
  derivative : ∀ᵐ t ∂volume.restrict (lived z), HasDerivAt
    (fun s => ‖particleMomentum z s‖) (radialRate y i z t) t
  change : ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
    ‖particleMomentum z s‖ - ‖particleMomentum z r‖ = ∫ t in Ioc r s, radialRate y i z t

theorem Ledger.magnitude (p : Ledger D y i univ P Q) :
    ∀ᵐ z ∂P, Magnitude y i z := by
  have k (n : ℕ) := p.on_lifetime (radial_test y i (smoothing_pos n))
    (fun _ => by simp [Transition.Jet.bracket])
  filter_upwards [p.motion,ae_all_iff.mpr k] with z h e
  have b (r s : ℝ) (u : (z first).1 ≤ r) (v : r ≤ s) (w : s ≤ (z last).1) :
      ‖particleMomentum z s‖ - ‖particleMomentum z r‖ = ∫ t in Ioc r s, radialRate y i z t := by
    apply tendsto_nhds_unique
      ((shell_limit (particleMomentum z s)).sub (shell_limit (particleMomentum z r)))
    exact (radial_integral_limit y i z r s).congr' (Eventually.of_forall fun n =>
      ((e n).2 r s u v w).symm)
  have a : IntegrableOn (radialRate y i z) (Ioc (z first).1 (z last).1) :=
    Integrable.of_bound (radialRate_meas y i z).aestronglyMeasurable (y.u i).M
      (ae_of_all _ fun t => (radialRate_bound y i z t).trans (electricForce_bound _ _ _ _))
  have l := work_derivative (f:=fun t => ‖particleMomentum z t‖) h.ordered a
    (fun _ q => b _ _ le_rfl q.1 q.2)
  exact ⟨l.1,l.2,b⟩

theorem electricPower_bound (y : SI.System W) (i : Fin 4) (z : Book) (t : ℝ) :
    ‖electricPower y i z t‖ ≤ Fusion.keV * ‖pathElectric y i z t‖ := by
  have h : electricPower y i z t = Fusion.keV *
      ⟪Capped.speedField (SI.rest i) (particleMomentum z t),pathElectric y i z t⟫ := by
    rw [electricPower,particleVelocity,SI.speed,real_inner_smul_right,
      pathElectric,electricForce,real_inner_smul_right,real_inner_comm (y.E t (particlePosition z t))]
    unfold Fusion.keV
    ring
  rw [h,norm_mul,Real.norm_of_nonneg (by norm_num [Fusion.keV] : 0 ≤ Fusion.keV)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num [Fusion.keV])
  exact (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Capped.speed_bound (SI.rest_pos i) _))

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
