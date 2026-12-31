/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftMoment
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffRate

/-! # A rate-independent prediction of total squared displacement -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open Fast
variable {Y : ℝ → RelJump.Square}

def Diffusive (r : Physical d L hi α K) (Y : ℝ → RelJump.Square) (D : Set Space) (E : ℝ) :=
  ∀ Q : Fin 4 → Measure Book,
    (∀ i, Gross.Tree.Kinetic.Covariant D r.system i (Q i)) →
      ∀ i : Fin 4, |α i.castSucc.castSucc * totalSquare (Q i) -
        Inventory.diffusion D Y i| ≤ E

/-- The error is measured in the scaled second moment. The rates of
different species need no mutual comparison. -/
theorem diffusion_rate (f : Charged.Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) {D : Set Space} (o : Cuts.Regular D) (k : 0 ≤ K) :
    ∃ H > (0 : ℝ), ∃ C > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1, ∀ α : Fin 6 → ℝ,
    (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
      ∀ r : Physical d L hi α K, Diffusive r Y D (C * η) := by
  obtain ⟨H,hp,C,c,j⟩ := f.diffusion_rate_on h y o
  have p : 0 ≤ totalPrice b S w Λ L K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max H 1,hp.trans_le (le_max_left ..),totalPrice b S w Λ L K + C,
    add_pos_of_nonneg_of_pos p c,?_⟩
  intro η e α g a r Q q i
  have j₁ := j η e α g
    (fun i s => (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg _)).trans
      (a i s)) r i
  have j₂ := variance r h.room.le k o q e i
    ((div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _)).trans
      (a i.castSucc.castSucc (by fin_cases i <;> norm_num)))
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add j₂ j₁)

theorem Diffusive.brownian {r : Physical d L hi α K} (s : Diffusive r Y D C)
    (q : ∀ i, ∃ B, WeakSDE D r.system i (Q i) B) (i : Fin 4) :
    |α i.castSucc.castSucc * totalSquare (Q i) - Inventory.diffusion D Y i| ≤ C :=
  s Q (fun j => (q j).choose_spec.toCovariant) i

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
