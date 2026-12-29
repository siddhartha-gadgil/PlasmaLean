/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointDaughter

/-! # Projecting the exact six-species traces onto a daughter equation -/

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

variable {P : Parameters} {b : Calibrated} {M L R : ℝ} {W : Set Space}
    {w : ℝ → Space → Mild.Cell} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {g : Fin 6 → Spacetime → Space → ℝ} {G : Total}
    {A : PhaseMoment.Field Space} {i : Fin 6} {α q : Fin 6 → ℝ}


/-- The kinetic equation is recovered for arbitrary daughter masses,
without an independent regularity assumption on either daughter. -/
theorem observe_daughter
    (r : Every.Traces b P masses q (fun i s => α i/s^3) 10 L R M g G U H J w)
    (pos : ∀ i, 0 ≤ α i) (m : 0 ≤ M) (d : Reads W i A (q i) U H J) :
    ∃ u : Cuts.Capped W, Daughter u b P w i A (α i) := by
  obtain ⟨N,D,_,_,pd,h⟩ := Spatial.profiles b P L m
  obtain ⟨f⟩ := h r
  obtain ⟨T,tb⟩ := d.bd D pd
  let u : Spatial.Slot :=
    { R := D
      pos := pd
      M := max 0 (max M (max N T))
      nonneg := le_max_left _ _
      f := f.f i
      S := f.Q i
      A := fun t x p => A t (SI.light • x) p
      V := V (masses i)
      Ω := fun h p => (α i/‖p‖^3) * Bath.AngleTest.lap h p
      velocity := Average.V_smooth (masses_pos i)
      density := f.meas_f i
      source := f.meas_Q i
      acceleration := d.meas.comp ((measurable_fst.fst.prodMk
        (measurable_fst.snd.const_smul SI.light)).prodMk measurable_snd)
      bd := by
        intro t x
        filter_upwards [f.bounds i t x,tb t (SI.light • x)] with p hp e
        exact ⟨⟨hp.1.1,hp.1.2.trans (le_max_of_le_right (le_max_left ..))⟩,
          hp.2.trans (le_max_of_le_right (le_max_of_le_right (le_max_left ..))),
          e.trans (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))⟩
      angular := angular_bound (SheetRun.cube_rates pos rfl D).2.2 i
      law := fun _ _ => Spatial.empty_law _ _ _ _ }
  have k : Spatial.Linked u i (meterSet W) b P masses q (fun i s => α i/s^3) L g U H J w :=
    ⟨f.phase i,r.ae,f.source i,d.fields,rfl,fun _ _ => rfl⟩
  refine ⟨Spatial.Slot.si u W (k.equation (G := G) r.trace),
    fun t x => (f.phase i t (Spatial.back x)).units,
    fun t x => (f.source i t (Spatial.back x)).units,rfl,?_,fun _ _ => rfl⟩
  funext t x p
  change A t (SI.light • (SI.light⁻¹ • x)) p = _
  rw [smul_inv_smul₀ Spatial.light_pos.ne']

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
