/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventorySlice

/-! # Storage and loss inequalities on each fixed measurable window -/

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


namespace Inventory

variable {A : Set Space} {R K t : ℝ} {V : ℝ → RelJump.Square}

theorem heat_integrable (m : volume A ≠ ⊤) (X : RelJump.Square) (R : ℝ) :
    Integrable (Charged.moment X (heat R)) (volume.restrict A) := by
  have fi : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact m.lt_top⟩
  have h : Bound (⇑X) (size X) := ⟨Lp.memLp X,le_rfl⟩
  exact ((Charged.moment_bound h (heat_mem R)).1.restrict A).integrable (by norm_num)

theorem Probe.store (o : Probe A (heat R)) (m : volume A ≠ ⊤) (n : Reaches b.P L R)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) (p : ContinuousOn V (Ioo 0 10))
    (g : ∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt Y (V t) t ∧ ReactionSlice b L (Y t) (V t)) :
    Store (fun t => o.op (Y t)) (fun t => o.op (V t)) (2636.4 * volume.real A) := by
  refine ⟨o.op.continuous.comp_continuousOn y.continuous, o.op.continuous.comp_continuousOn p,
    fun u a => o.op.hasFDerivAt.comp_hasDerivAt u (g u a).1, empty_initial o y,
    fun _ a => held_nonneg h y o a,?_,?_⟩
  · intro u a
    rw [o.apply]
    refine (integral_mono_ae (heat_integrable m (V u) R)
      (integrableOn_const (C:=(2636.4:ℝ)) m)
      (ae_restrict_of_ae (((g u a).2.moment n).mono fun _ j => j.2))).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  intro u a
  rw [o.apply,o.apply,← integral_const_mul]
  exact integral_mono_ae ((heat_integrable m (Y u) R).const_mul _) (heat_integrable m (V u) R)
    (ae_restrict_of_ae (((g u a).2.moment n).mono fun _ j => j.1))

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
