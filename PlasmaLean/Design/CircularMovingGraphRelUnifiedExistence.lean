/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedSelect

/-! # Existence with the measured ten-second finite-pulse tests -/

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

open Conduction Conduction.PlanarResponse.Opening




/-- The calibrated finite-pulse model. The winding strength is chosen
before the scattering coefficients and the physical dilation. Each
sufficiently large dilation supports the original launch and nontrivial
changes in the two layers, with the same launch equilibrium, ideal
fixed-wall test and error goals. The released field is required to remain
an exact equilibrium only in the protected core. -/
theorem ten_second_witnesses (τ b η γ : ℝ) (pt : 0 < τ) (pb : 0 < b)
    (pη : 0 < η) (pg : 0 < γ) {width : ℝ} (pw : width ∈ Ioc (0:ℝ) (SI.light*20))
    (minField : ℝ) :
    ∃ d : Device τ b, minField < d.l ∧ d.Ideal ∧
    ∀ θ₀ > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits d.v θ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002,
      ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y Gyro.epsVac d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) → ∀ minD e b' z f u : ℝ,
        0 < e → 0 < b' → 0 < z → 0 < f → 0 < u →
        ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
          d.Witnesses x y Gyro.epsVac θ width η γ α Λ minD e b' z f u σ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,choose⟩ := ten_second_unified τ b pt pb
  obtain ⟨d,big,_,_,_,_,all⟩ := choose η γ pη pg width pw minField
  refine ⟨d,big,d.ideal,?_⟩
  intro θ₀ p
  obtain ⟨θ,i,fit,live⟩ := all θ₀ p
  refine ⟨θ,i,fit,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy,r,test⟩ := d.ten_seconds.2 c hc
  exact ⟨x,y,hx,hy,r,(test Gyro.epsVac Gyro.eps_pos).1,
    fun _ pos minD _ _ _ _ _ pe pb pz pf pu =>
      (live x y).witnesses pos minD pe pb pz pf pu⟩


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
