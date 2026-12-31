/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRate

/-! # Uniform budget on a finite quiet observation window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



theorem Controlled.quiet_budget (c : Controlled d L hi) (h : Chamber d L hi) (f : L ≤ F)
    (ma : MeasurableSet A) (q : Quiet d A) (m : MeasurableSet D)
    (n : volume D ≠ ⊤) (u : D ⊆ expand Λ A) :
    ∃ H > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ,
      (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
        |Stability.burn v.a.p b.P r.cells D t| ≤ η*t ∧
        |alphaEnergy v.a.p r.cells D t| ≤ η*t := by
  obtain ⟨H,p,C,x,w⟩ := c.quiet_rate h f
  let M := 1 + C * Real.sqrt (volume.real D)
  have a : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have e := zero_lt_one.trans_le a
  refine ⟨H*M^2,by positivity,?_⟩
  intro η i α r l K z t j
  have s : η/M ∈ Ioc (0:ℝ) 1 := ⟨div_pos i.1 e,(div_le_self i.1.le a).trans i.2⟩
  have k := w _ s α r (fun i o => by
    rw [div_pow,div_div_eq_mul_div]
    exact l i o) z A ma q D m n u t j
  have g : min t (η/M) * C * Real.sqrt (volume.real D) * t ≤ η*t := by
    apply mul_le_mul_of_nonneg_right _ j.1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (le_min j.1 s.1.le)).trans ((le_div_iff₀ e).mp (min_le_right ..))
  exact ⟨k.2.1.trans g,k.2.2.trans g⟩

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
