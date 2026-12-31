/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullLaw

/-! # Exact dipoles and a purely electric correction in the physical units -/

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


open Spectral

def physicalE (ε : ℝ) (Y : MaxwellGroup.State) (x : Space) :=
  electricUnit ε • readE (Y (Spatial.back x))

def physicalB (ε : ℝ) (Y : MaxwellGroup.State) (x : Space) :=
  magneticUnit ε • readB (Y (Spatial.back x))

theorem pure_ae {Y : MaxwellGroup.State} (e : Onset.project Y = Y) :
    ∀ᵐ z, readB (Y z) = 0 := by
  have v := Onset.select.coeFn_compLpL Y
  rw [show Onset.select.compLpL 2 volume Y = _ from e] at v
  filter_upwards [v] with z j
  rw [show Y z = Onset.select (Y z) from j,Onset.select,
    ContinuousLinearMap.comp_apply]
  ext x
  fin_cases x <;> simp [readB,injection]

theorem transfer (r : Physical d L hi α K) (i : t ∈ Icc (0:ℝ) 10)
    (X Y : MaxwellGroup.State) (q : Onset.project Y = Y) :
    let R := actual r t - field v d.width d.length - (X + Y)
    (MemLp (r.system.E t - physicalE ε (X + Y)) 2 volume ∧
      (∫ z, ‖r.system.E t z - physicalE ε (X + Y) z‖^2) ≤
        scale (electricUnit ε) readE * ‖R‖^2) ∧
    (MemLp (r.system.B t - r.system.B 0 - physicalB ε X) 2 volume ∧
      (∫ z, ‖r.system.B t z - r.system.B 0 z - physicalB ε X z‖^2) ≤
        scale (magneticUnit ε) readB * ‖R‖^2) := by
  intro R
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  let A := field v d.width d.length
  have y := h.ae (Lp.coeFn_sub (actual r t - A) (X + Y))
  have b := h.ae (Lp.coeFn_sub (actual r t) A)
  have m := h.ae (field_ae v d.width d.length)
  constructor
  · apply scale_read
    filter_upwards [r.fields t i,y,b,m] with x a j k l
    unfold R
    rw [Pi.sub_apply,a.1,physicalE,j,Pi.sub_apply,k,Pi.sub_apply,map_sub,
      map_sub,show A (Spatial.back x) = _ from l,read_electric,sub_zero,smul_sub]
    rfl
  apply scale_read
  filter_upwards [r.fields t i,y,b,h.ae (pure_ae q),r.fields 0 (by norm_num),
    h.ae (Lp.coeFn_add X Y)] with x a j k l w f
  have e : actual r 0 = A := by simp [actual,forced,interaction,free_zero,A]
  change r.system.B t x - r.system.B 0 x - physicalB ε X x = _
  unfold R
  rw [a.2,w.2,smul_add,smul_add,add_sub_add_right_eq_sub,physicalB,j,Pi.sub_apply,
    k,Pi.sub_apply,f,Pi.add_apply,map_sub,map_sub,map_add,l,add_zero,smul_sub,smul_sub]
  rw [← e]
  rfl

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
