/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionVolume

/-! # A uniform two-threshold form of the kinetic slice test -/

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

/-- For any density governed by the balance, one interior departure
persists for a nonzero time with a uniform gap and uniform volume. -/
theorem sustained (op : IsOpen W) (b : Balance W 10 M ρ S J)
    {u v t : ℝ} (hu : 0 ≤ u) (hv : v ≤ 10) (ht : t ∈ Ioo u v)
    (n : ¬ (ρ t =ᵐ[volume.restrict W] ρ 0)) :
    ∃ I : Set ℝ, IsOpen I ∧ I.Nonempty ∧ I ⊆ Ioo u v ∧
      ∃ η V : ℝ, 0 < η ∧ 0 < V ∧ ∀ w ∈ I,
        ENNReal.ofReal V ≤ volume {x | x ∈ W ∧ η < ‖ρ w x - ρ 0 x‖} := by
  obtain ⟨g,c,k,s,d,p,I,o,a,l,h⟩ := open_reading op b hu hv ht n
  obtain ⟨η,V,e,r,m⟩ := signal_volume op.measurableSet (add_nonneg b.pos b.pos) c.continuous k s p
  refine ⟨I,o,a,l,η,V,e,r,?_⟩
  intro w hw
  have i := l hw
  have f := b.density w ⟨hu.trans i.1.le,i.2.le.trans hv⟩
  have q := b.density 0 ⟨le_rfl,b.duration⟩
  have x := h w hw
  rw [testMass,testMass,← integral_sub
    (probe_integrable op.measurableSet c.continuous k s f.1 f.2)
    (probe_integrable op.measurableSet c.continuous k s q.1 q.2)] at x
  simp_rw [← mul_sub] at x
  have y : ∀ᵐ z ∂volume.restrict W, ‖ρ w z - ρ 0 z‖ ≤ M + M := by
    filter_upwards [f.2,q.2] with z pz qz
    exact (norm_sub_le _ _).trans (add_le_add pz qz)
  apply (m _ (f.1.sub q.1) y x).trans
  exact measure_mono fun _ j => ⟨s j.1,j.2⟩

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
