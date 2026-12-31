/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionRescale

/-! # All-rate field expansion without a propagator -/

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


open Spectral.Full (dipoles realTime)
open Onset.Relaxation Moment

theorem dipoles_law (d : Loaded b W S w Λ) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ t ∈ Ioc (0:ℝ) c,
      ‖dipoles d α t - (transient d α t +
        t^2 • Moment.induction d.profile.data (realTime α t))‖ ≤ η*t^2 := by
  let l := d.profile.data
  obtain ⟨c,q,k⟩ := taylor_deficit l p
  refine ⟨c,q,?_⟩
  intro α h t i
  have a : IntervalIntegrable (Relaxation.deficit l α) volume 0 t :=
    (interval l 0 (h 0) i.1.le).add (interval l 2 (h 2) i.1.le)
  have b : IntervalIntegrable (travel l α t) volume 0 t :=
    (travel_cont l α t).intervalIntegrable 0 t
  have e := propagated_error i.1 a (a.add b)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s w => k α h t i s w)
  have z := mul_le_mul_of_nonneg_left e i.1.le
  nth_rw 1 [← Real.norm_of_nonneg i.1.le] at z
  rw [← norm_smul,smul_sub,smul_inv_smul₀ i.1.ne',smul_inv_smul₀ i.1.ne',
    intervalIntegral.integral_add a b,induction_scaled l i.1 h] at z
  rw [transient,profile_scaled d.profile.data i.1 h,smul_inv_smul₀ i.1.ne']
  exact z.trans_eq (by ring)

/-- The coefficient following the unpropagated electric dipole. Its
electric projection is `cubeJet` and its magnetic part is generated
by the two active currents. -/
def secondJet (r : Physical d L hi α K) (A : Fin 6 → ℝ≥0∞) :=
  cubeJet r A + Moment.induction d.profile.data A

theorem secondJet_fixed (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K) :
    secondJet r = secondJet r₀ := by
  exact rfl

theorem secondJet_cont (r : Physical d L hi α K) (h : b.Q ≤ L) :
    Continuous (secondJet r) := (cubeJet_cont r h).add (induction_cont d.profile.data)

theorem secondJet_electric (r : Physical d L hi α K) (h : b.Q ≤ L)
    (A : Fin 6 → ℝ≥0∞) :
    Onset.project (secondJet r A) = cubeJet r A := by
  rw [secondJet,map_add,cubeJet,orbit_electric r h,induction_magnetic,add_zero]

theorem secondJet_four (r : Physical d L hi α K) (m : b.Q ≤ L)
    {A B : Fin 6 → ℝ≥0∞} (e : ∀ j : Fin 6, j ≠ 3 → j ≠ 5 → A j = B j) :
    secondJet r A = secondJet r B := by
  rw [secondJet,secondJet,cubeJet_four r m e,induction_only d.profile.data A B
    (e 0 (by norm_num) (by norm_num)) (e 2 (by norm_num) (by norm_num)) ]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
