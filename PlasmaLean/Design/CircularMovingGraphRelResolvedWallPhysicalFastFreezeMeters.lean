/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeSpin

/-! # Pointwise in time estimate for charged fusion and deposition in a quiet set -/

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



variable {X V Z : Total} {B R : ℝ}

/-- A charged meter measured on the true solution. The comparison includes
the angular transient from the first instant. -/
def LocalMeters (r : Physical d L hi α K) (D : Set Space) (t : ℝ) (B : ℝ) :=
  |Stability.count v.a.p b.P r.cells D t| ≤ B ∧
  |∫ z in D, Operation.lossK v.a.p b.P (r.cells t z)| ≤ B ∧
  |Inventory.birth r D t| ≤ B ∧
  |alphaRate v.a.p r.cells D t| ≤ B

theorem Quiet.meters (q : Quiet d A) (ma : MeasurableSet A)
    (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y)
    {r : Physical d L hi α K} (k : PowerForecast r Y η B R)
    (j : 0 ≤ η) (b₀ : 0 ≤ B) (r₀ : 0 ≤ R) (p : t ∈ Icc (0:ℝ) 10)
    (m : MeasurableSet D) (n : volume D ≠ ⊤) (u : D ⊆ expand Λ A) :
    LocalMeters r D t (min t η * max B R * Real.sqrt (volume.real D)) := by
  obtain ⟨X,V,Z,a,l,v₀,e,i,w,_,z⟩ := k t p
  have g : ∀ᵐ x ∂volume.restrict D, rawGate v.a.p (atPoint X x) = 0 ∧
      rawGate v.a.p (atPoint V x) = 0 ∧ rawGate v.a.p (atPoint Z x) = 0 := by
    filter_upwards [ae_restrict_mem m,ae_restrict_of_ae (q.inactive ma h f y p a),
      ae_restrict_of_ae (spinning_count y l v₀),ae_restrict_of_ae q,
      ae_restrict_of_ae (q.gate y (v₀.trans y.initial.symm))] with x m h b w o
    exact ⟨(h (u m)).2.1,gate_below (by rw [b]; exact w (u m)) _,o (u m)⟩
  have j₀ := le_min p.1 j
  have s (G : Cell → ℝ) (zero : ∀ T : Cell, rawGate v.a.p T = 0 → G T = 0)
      (k : Energy (r.cells t) X V Z t η B G) :
      |∫ x in D, G (r.cells t x)| ≤ min t η * max B R * Real.sqrt (volume.real D) := by
    have l := k.1.window (mul_nonneg j₀ b₀) n
    have e : (∫ x in D, G (r.cells t x)) =
        ∫ x in D, G (r.cells t x) - G (atPoint X x) -
          (G (atPoint V x) - G (atPoint Z x)) := by
      apply integral_congr_ae
      filter_upwards [g] with x h
      rw [zero _ h.1,zero _ h.2.1,zero _ h.2.2,sub_zero,sub_zero,sub_zero]
    rw [e]
    exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) j₀)
      (Real.sqrt_nonneg _))
  refine ⟨s _ (fun T k => by rw [Operation.events,k,zero_mul]) e,
    s _ (fun T k => by rw [Operation.lossK,k,zero_mul]) i,
    s _ (fun T k => by rw [Operation.produced,k,zero_mul]) w,?_⟩
  have l := z.window (mul_nonneg j₀ r₀) n
  have e : alphaRate v.a.p r.cells D t = ∫ x in D, Operation.deposit v.a.p (r.cells t x) -
      Operation.deposit v.a.p (atPoint X x) := by
    apply integral_congr_ae
    filter_upwards [g] with x h
    rw [Operation.deposit,Operation.deposit,h.1,zero_mul,sub_zero]
  rw [e]
  exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right ..) j₀)
    (Real.sqrt_nonneg _))

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
