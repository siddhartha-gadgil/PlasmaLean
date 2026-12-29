/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointAttach

/-! # Join neutron histories to both incident histories at the physical collision -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


variable {M L : ℝ} {D : Set Space} {y z : SI.System W} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}


/-- Convert the reference observer's state back to physical neutron momentum. -/
def unscale (s : State) : State := (s.1,s.2.1,ratio⁻¹ • s.2.2)

theorem unscale_normalize (s : State) : unscale (normalize s) = s := by
  simp [unscale,normalize,inv_smul_smul₀ ratio_pos.ne']

def event (a : Linked) : Mark := a.1.1

abbrev WithNeutron := Linked × Enlarged

/-- One physical neutron history per fusion, and every post-initial
neutron history assigned to its actual reaction. -/
structure JoinedNeutron (m : Measure Linked) (F : Measure Book)
    (Q : Measure WithNeutron) : Prop extends StartsAt m F (phaseN ∘ event) Q where
  birth : ∀ᵐ z ∂Q, 0 < (event z.1).1 ∧ (event z.1).1 < 10 ∧
    unscale (travel z.2.1 (event z.1).1) = read Local.neutron (event z.1) ∧
    (exitState z.2.1).1 = 10

/-- Disintegrate at the measured entry state. Neither incident path
nor the reaction angle is resampled. -/
theorem join_neutron (d : Regular D) (g : Operation.Cells P M L w) (h : Thermal y b P w)
    (e : Daughter u b P w 5 0 κ) (n : NeutronObserver z u κ) (p : WeakSDE D z 3 F U)
    {X Y : Measure Book} {m : Measure Linked}
    (j : Participants X Y (reactions D y b P w) m) :
    ∃ Q, JoinedNeutron m F Q := by
  have := j.finite
  have me : Measurable event := measurable_fst.fst
  have k : m.map (phaseN ∘ event) = created D z 3 := by
    have a : m.map event = _ := j.events
    rw [← Measure.map_map phaseN_meas me,a,neutron_map g h e n]
  obtain ⟨Q,b⟩ := attach_start d p (phaseN_meas.comp me) k
  refine ⟨Q,b,?_⟩
  filter_upwards [b.depart d p,b.survives p (no_neutron_sink g e n D)] with r l v
  refine ⟨l.1,l.2.1.trans_eq v,?_,v⟩
  have a : travel r.2.1 (event r.1).1 = normalize (read Local.neutron (event r.1)) :=
    l.2.2.2
  rw [a,unscale_normalize]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
