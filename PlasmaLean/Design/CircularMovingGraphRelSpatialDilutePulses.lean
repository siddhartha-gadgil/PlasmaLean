/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteExperiment

/-! # Existence with physical electromagnetic and thermal equations on the same clock -/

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




open Conduction Fields.QSRank
variable {τ b : ℝ} (d : Device τ b)

/-- The geometry and the preparation precede the choice of the upper
bound on the measured field. The six rate thresholds can depend on
the dilution, the reading width and the relative accuracy. -/
def Pulses (ρ Bmax : ℝ) : Prop :=
  ∀ c ∈ Icc (52000:ℝ) 52002,
  ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
    Reacting x y pulsePermeability d.v d.H ∧
    ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧
      LaunchJumps x y (Gyro.epsVac/a^2) d.v d.H ∧
      ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H, ∀ δ : ℝ, 0 < δ →
      ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧
      ∀ α : Fin 6 → ℝ, (∀ i, A i ≤ α i) →
      ∀ draw : ℝ≥0, ∀ minD e m z f : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
        Experiment d a ρ Bmax H h δ x y d.markedCuts α draw minD e m z f


theorem Family.pulses {ρ Bmax : ℝ} (f : Family d ρ Bmax) : Pulses d ρ Bmax := by
  intro c hc
  obtain ⟨x,y,hx,hy,r,j⟩ := f c hc
  refine ⟨x,y,hx,hy,r,?_⟩
  filter_upwards [j] with a u
  obtain ⟨ha,e,H,pH,w⟩ := u
  refine ⟨ha,e,H,pH,?_⟩
  intro h ph δ pδ
  obtain ⟨A,pA,m⟩ := w h ph δ pδ
  refine ⟨A,pA,?_⟩
  intro α l draw D e m' z f pe pm pz pf
  exact Observed.experiment d ha (m α l draw D e m' z f pe pm pz pf)

/-- The ceiling is local to the protected tube. Neither duration nor
linear scale has a prescribed upper bound. -/
theorem pulses (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) (M : ℝ) :
    ∃ (d : Device τ b) (ρ : ℝ), M < d.l ∧ 0 < ρ ∧ d.Ideal ∧
      ∀ Bmax : ℝ, 0 < Bmax → Pulses d ρ Bmax := by
  obtain ⟨d,ρ,big,p,w,h⟩ := existence τ b pt pb M
  exact ⟨d,ρ,big,p,w,fun a pa => Family.pulses d (h a pa)⟩

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
