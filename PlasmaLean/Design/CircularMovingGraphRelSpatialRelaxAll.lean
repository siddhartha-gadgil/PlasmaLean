/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSurvey
public import PlasmaLean.Design.CircularMovingGraphRelSpatialTenSeconds

/-! # Ten seconds with an arbitrarily small signed meridional reading -/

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
namespace Relaxation
namespace Aperture

open Conduction
open Fields.QSRank
variable {τ b : ℝ} (d : Device τ b)


/-- Every device admits a common launch for all sufficiently narrow
normalized meridional bands. For each minimum width and relative
target the six rate thresholds precede all pulse and error requests. -/
theorem ten_seconds : d.Ideal ∧ ∀ c ∈ Icc (52000:ℝ) 52002,
    ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧
      ∀ ε : ℝ, 0 < ε → LaunchJumps x y ε d.v d.H ∧ 0 < perScale d ε ∧
      ∃ H : ℝ, 0 < H ∧ ∀ h ∈ Ioc (0:ℝ) H, ∀ δ : ℝ, 0 < δ → ∃ A : Fin 6 → ℝ, (∀ i, 0 < A i) ∧
      ∀ α : Fin 6 → ℝ, (∀ i, A i ≤ α i) →
      ∀ draw : ℝ≥0, ∀ minD e m z f : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
        Measured d H h δ x y ε d.markedCuts α draw minD e m z f := by
  refine ⟨d.ideal,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy,r,h⟩ := d.ten_seconds.2 c hc
  refine ⟨x,y,hx,hy,r,?_⟩
  intro ε he
  obtain ⟨j,op,_⟩ := h ε he
  obtain ⟨H,pH,a⟩ := observe d op he
  have p := perScale_pos d he
  refine ⟨j,p,H,pH,?_⟩
  exact a

end Aperture
end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
