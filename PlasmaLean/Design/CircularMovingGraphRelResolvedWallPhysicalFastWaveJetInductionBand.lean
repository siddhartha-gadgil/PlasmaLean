/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionGlobal

/-! # Uniform positive loss away from the two vanishing corners -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Spectral.Full (realTime)

theorem selfLoss_floor (d : Loaded b W S w Λ) (p : 0 < σ) (R : ℝ) :
    ∃ u > (0:ℝ), ∀ (α : Fin 6 → ℝ) (t : ℝ), σ ≤ (α 0+α 2)*t →
      min (α 0*t) (α 2*t) ≤ R → u ≤ selfLoss d (realTime α t) := by
  let X : Set (Fin 6 → ℝ≥0∞) := {A |
    ENNReal.ofReal (σ/2) ≤ A 0 ∨ ENNReal.ofReal (σ/2) ≤ A 2}
  let Y : Set (Fin 6 → ℝ≥0∞) := {A |
    A 0 ≤ ENNReal.ofReal R ∨ A 2 ≤ ENNReal.ofReal R}
  have x : IsClosed X :=
    (isClosed_le continuous_const (continuous_apply 0)).union
      (isClosed_le continuous_const (continuous_apply 2))
  have y : IsClosed Y :=
    (isClosed_le (continuous_apply 0) continuous_const).union
      (isClosed_le (continuous_apply 2) continuous_const)
  have k : (X ∩ Y).Nonempty := by
    refine ⟨fun i => if i = 0 then ⊤ else 0,Or.inl ?_,Or.inr ?_⟩
    · simp
    simp
  obtain ⟨A,⟨a,b⟩,g⟩ := (x.inter y).isCompact.exists_isMinOn k (selfLoss_cont d).continuousOn
  have s := ENNReal.ofReal_pos.mpr (half_pos p)
  have z : 0 < selfLoss d A := by
    have h : 0 < A 0 ∨ 0 < A 2 := a.imp (s.trans_le ·) (s.trans_le ·)
    have j : A 0 ≠ ⊤ ∨ A 2 ≠ ⊤ :=
      b.imp (fun l => (l.trans_lt ENNReal.ofReal_lt_top).ne)
        (fun l => (l.trans_lt ENNReal.ofReal_lt_top).ne)
    exact mul_pos (by norm_num [pressureUnit,Fusion.keV,SI.light]) (Moment.retainedLoss_pos d h j)
  refine ⟨selfLoss d A,z,?_⟩
  intro α t h j
  apply g
  have e : σ/2 ≤ α 0*t ∨ σ/2 ≤ α 2*t := by
    by_contra! v
    linarith only [v.1,v.2,h]
  exact ⟨e.imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal,
    (min_le_iff.mp j).imp ENNReal.ofReal_le_ofReal ENNReal.ofReal_le_ofReal⟩

/-- Both rates may vary independently without bound. Their total exposure
must stay above σ while at least one exposure remains bounded by R. -/
theorem selfEnergy_drop (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < σ) (R : ℝ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ u > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
      σ ≤ (α 0+α 2)*t → min (α 0*t) (α 2*t) ≤ R →
      selfEnergy r t + u*t^2 ≤ selfEnergy r 0 := by
  obtain ⟨h,j,g⟩ := selfLoss_floor d p R
  obtain ⟨c,i,k⟩ := selfEnergy_law r₀ m (half_pos j)
  refine ⟨c,i,h/2,half_pos j,?_⟩
  intro α a K r t v z w
  linarith only [(abs_le.mp (k α a r t v)).1,
    mul_le_mul_of_nonneg_right (g α t z w) (sq_nonneg t)]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
