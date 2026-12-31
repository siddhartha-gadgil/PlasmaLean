/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveReading
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDifferentiate

/-! # Uniform spatial derivative bounds for supported current tests -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Relaxation
namespace Moment
variable {X : Species.Phase → ℝ} {G : Species.Momentum → Space}

/-- Only the spatial factor of the moment is differentiated. -/
theorem moment_support (a : TestProfile X) (G : Species.Momentum → Space) :
    tsupport (Velocity.moment X G) ⊆ Prod.fst '' tsupport X := by
  apply closure_minimal _ (a.compact.isCompact.image continuous_fst).isClosed
  intro x h
  by_contra k
  apply h
  apply integral_eq_zero_of_ae
  filter_upwards with p
  have z : (x,p) ∉ tsupport X := fun i => k ⟨_,i,rfl⟩
  rw [image_eq_zero_of_notMem_tsupport z,zero_smul]
  rfl

theorem moment_deriv (a : TestProfile X) (g : Continuous G) :
    fderiv ℝ (Velocity.moment X G) =
      fun x => ∫ p in Prod.snd '' tsupport (Angular.derivative X),
        Velocity.derivativeRow X G x p ∂Species.μ := by
  funext x
  rw [(Velocity.moment_diff a g x).2.fderiv]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p j
  have y : (x,p) ∉ tsupport (Angular.derivative X) := fun z => j ⟨_,z,rfl⟩
  simp [Velocity.derivativeRow,image_eq_zero_of_notMem_tsupport y]

theorem moment_smooth (a : TestProfile X) (g : Continuous G) :
    ContDiff ℝ 1 (Velocity.moment X G) := by
  refine contDiff_one_iff_fderiv.mpr
    ⟨fun x => (Velocity.moment_diff a g x).2.differentiableAt,?_⟩
  rw [moment_deriv a g]
  exact continuous_parametric_integral_of_continuous (Velocity.derivativeRow_cont a g)
    (a.derivative_compact.isCompact.image continuous_snd)

theorem derivative_bound (a : TestProfile X) {C : ℝ} (p : 0 ≤ C) :
    ∃ B > (0:ℝ), ∀ G : Species.Momentum → Space, Continuous G → (∀ y, ‖G y‖ ≤ C) →
      ∀ x, ‖fderiv ℝ (Velocity.moment X G) x‖ ≤ B := by
  let D := Prod.snd '' tsupport (Angular.derivative X)
  have k : IsCompact D := a.derivative_compact.isCompact.image continuous_snd
  obtain ⟨A,j⟩ := a.derivative_compact.exists_bound_of_continuous a.derivative_cont
  let U := ‖ContinuousLinearMap.inl ℝ Space Space‖
  refine ⟨1+Species.μ.real D*(|A| * U*C),by unfold U; positivity,?_⟩
  intro G g i x
  rw [moment_deriv a g]
  have m : ∀ᵐ y ∂Species.μ.restrict D, ‖Velocity.derivativeRow X G x y‖ ≤ |A| * U*C := by
    filter_upwards with y
    rw [Velocity.derivativeRow,ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((j _).trans (le_abs_self A)) (norm_nonneg _)))
        (i y) (norm_nonneg _) (by positivity)
  refine (norm_integral_le_of_norm_le (integrableOn_const k.measure_lt_top.ne) m).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  exact le_add_of_nonneg_left zero_le_one

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
