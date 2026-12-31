/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetLimit

/-! # Measured second-order fields for fixed geometry -/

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

def quotientE (r : Physical d L hi α K) (t : ℝ) :=
  (t^2)⁻¹ • r.system.E t

def quotientB (r : Physical d L hi α K) (t : ℝ) :=
  (t^2)⁻¹ • (r.system.B t - r.system.B 0)

def leading (r : Physical d L hi α K) (s u : ℝ) (x : Space) :=
  electricUnit ε • readE (jet r s u (Spatial.back x))

theorem converted (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K) (s u : ℝ)
    (i : t ∈ Icc (0:ℝ) 10) :
    let A := (t^2)⁻¹ • (actual r t - field v d.width d.length) - jet r₀ s u
    (MemLp (quotientE r t - leading r₀ s u) 2 volume ∧
      (∫ z, ‖quotientE r t z - leading r₀ s u z‖^2) ≤
        scale (electricUnit ε) readE * ‖A‖^2) ∧
    (MemLp (quotientB r t) 2 volume ∧
      (∫ z, ‖quotientB r t z‖^2) ≤ scale (magneticUnit ε) readB * ‖A‖^2) := by
  intro A
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  let U := field v d.width d.length
  have y := h.ae (Lp.coeFn_sub ((t^2)⁻¹ • (actual r t - U)) (jet r₀ s u))
  have b := h.ae (Lp.coeFn_sub (actual r t) U)
  have n := h.ae (Lp.coeFn_smul (t^2)⁻¹ (actual r t - U))
  have m := h.ae (field_ae v d.width d.length)
  constructor
  · apply scale_read
    filter_upwards [r.fields t i,y,b,m,n] with x a j k l o
    change (t^2)⁻¹ • r.system.E t x - leading r₀ s u x = _
    unfold A
    rw [a.1,leading,j,Pi.sub_apply,o,Pi.smul_apply,k,Pi.sub_apply,map_sub,map_smul,
      map_sub,show U (Spatial.back x) = _ from l,read_electric,sub_zero,smul_sub,smul_comm]
    rfl
  apply scale_read
  filter_upwards [r.fields t i,y,b,h.ae (no_magnetic r₀ s u),r.fields 0 (by norm_num),n]
    with x a j k l w o
  have e : actual r 0 = U := by simp [actual,forced,interaction,free_zero,U]
  change (t^2)⁻¹ • (r.system.B t x - r.system.B 0 x) = _
  unfold A
  rw [a.2,w.2,smul_add,smul_add,add_sub_add_right_eq_sub,j,Pi.sub_apply,o,Pi.smul_apply,k,
    Pi.sub_apply,map_sub,map_smul,map_sub,l,sub_zero,← smul_sub,smul_comm]
  rw [← e]
  rfl

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
