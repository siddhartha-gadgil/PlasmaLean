/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionLaw

/-! # Separated electric and magnetic increments in physical coordinates -/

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


theorem pureB_ae {Y : MaxwellGroup.State} (h : Onset.project Y = 0) :
    ∀ᵐ z, readE (Y z) = 0 := by
  have v := Onset.select.coeFn_compLpL Y
  rw [show Onset.select.compLpL 2 volume Y = 0 from h] at v
  filter_upwards [v,Lp.coeFn_zero 2 volume (E:=MaxwellGroup.Fiber)] with z j g
  apply norm_eq_zero.mp
  rw [← Species.electric_norm]
  have k : Species.electric (readE (Y z)) = 0 := j.symm.trans g
  rw [k,norm_zero]

theorem separate (r : Physical d L hi α K) (i : t ∈ Icc (0:ℝ) 10)
    (X Y : MaxwellGroup.State) (p : Onset.project X = 0) (q : Onset.project Y = Y) :
    let R := actual r t - field v d.width d.length - (X + Y)
    (MemLp (r.system.E t - physicalE ε Y) 2 volume ∧
      (∫ z, ‖r.system.E t z - physicalE ε Y z‖^2) ≤
        scale (electricUnit ε) readE * ‖R‖^2) ∧
    (MemLp (r.system.B t - r.system.B 0 - physicalB ε X) 2 volume ∧
      (∫ z, ‖r.system.B t z - r.system.B 0 z - physicalB ε X z‖^2) ≤
        scale (magneticUnit ε) readB * ‖R‖^2) := by
  obtain ⟨⟨a,b⟩,g⟩ := transfer r i X Y q
  have h : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  have e : physicalE ε (X + Y) =ᵐ[volume] physicalE ε Y := by
    filter_upwards [h.ae (pureB_ae p),h.ae (Lp.coeFn_add X Y)] with z u w
    rw [physicalE,w,Pi.add_apply,map_add,u,zero_add,physicalE]
  refine ⟨⟨a.ae_eq (EventuallyEq.rfl.sub e),le_trans (le_of_eq ?_) b⟩,g⟩
  exact integral_congr_ae (e.mono fun z k => by dsimp only; rw [k])

open Spectral.Full (realTime)
def electricTerm (r₀ : Physical d L hi a K₀) (α : Fin 6 → ℝ) (t : ℝ) :=
  transient d α t + t^2 • cubeJet r₀ (realTime α t)

def magneticTerm (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) :=
  t^2 • Moment.induction d.profile.data (realTime α t)

theorem magnetic_pure (d : Loaded b W S w Λ) (α : Fin 6 → ℝ) (t : ℝ) :
    Onset.project (magneticTerm d α t) = 0 := by
  rw [magneticTerm,map_smul,Moment.induction_magnetic,smul_zero]

theorem electric_pure (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : ∀ i, 0 ≤ α i)
    (i : 0 ≤ t) :
    Onset.project (electricTerm r₀ α t) = electricTerm r₀ α t := by
  rw [electricTerm,transient,Relaxation.profile,map_add,map_smul,map_add,map_smul,
    project_average _ _ (mul_nonneg (p 0) i),project_average _ _ (mul_nonneg (p 2) i),
    cubeJet,orbit_electric r₀ h]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
