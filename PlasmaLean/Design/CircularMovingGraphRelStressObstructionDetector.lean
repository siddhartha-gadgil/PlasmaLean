/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionContinuity

/-! # From one distinct kinetic slice to a persistent detector signal -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {W : Set Space} {M : ℝ} {g : Space → ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space} {f : Space → ℝ}

/-- A smooth compact detector has a uniform positive signal gap from
launch over a nonempty open set of interior times. -/
theorem open_reading (op : IsOpen W) (b : Balance W 10 M ρ S J)
    {u v t : ℝ} (hu : 0 ≤ u) (hv : v ≤ 10) (ht : t ∈ Ioo u v)
    (n : ¬ (ρ t =ᵐ[volume.restrict W] ρ 0)) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧
      ∃ d : ℝ, 0 < d ∧ ∃ I : Set ℝ, IsOpen I ∧ I.Nonempty ∧ I ⊆ Ioo u v ∧
        ∀ w ∈ I, d < ‖testMass g ρ w - testMass g ρ 0‖ := by
  have sub : Ioo u v ⊆ Icc (0:ℝ) 10 := Ioo_subset_Icc_self.trans (Icc_subset_Icc hu hv)
  obtain ⟨g,c,k,s,q⟩ := separates op b (sub ht) n
  let L w := ‖testMass g ρ w - testMass g ρ 0‖
  have a := isOpen_Ioo.mem_nhds ht
  have l : ContinuousAt L t :=
    (((probe_continuous op.measurableSet b c k s).continuousAt (mem_of_superset a sub)).sub
      continuousAt_const).norm
  have pos : 0 < L t := norm_pos_iff.mpr (sub_ne_zero.mpr q)
  let d := L t/2
  have x : ∀ᶠ w in 𝓝 t, d < L w := l.eventually (lt_mem_nhds (half_lt_self pos))
  let A := {w | d < L w}
  refine ⟨g,c,k,s,d,half_pos pos,Ioo u v ∩ interior A,isOpen_Ioo.inter isOpen_interior,
    ⟨t,ht,mem_interior_iff_mem_nhds.mpr x⟩,inter_subset_left,?_⟩
  exact fun _ hw => interior_subset hw.2

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
