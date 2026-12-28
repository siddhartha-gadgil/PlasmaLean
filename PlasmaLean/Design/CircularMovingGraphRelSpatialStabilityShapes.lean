/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRadial
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTube

/-! # Boundary constants for all the occupied cuts at unit scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts GraphMetric.Dilation
variable {A O E B D S T U : Set Space} {L C K M t : ℝ}


/-- Returning a physical region to unit scale. -/
def pulled (L : ℝ) (D : Set Space) := (fun z : Space => L • z) ⁻¹' D

theorem pulled_back (p : 0 < L) (D : Set Space) :
    pulled L (Dilation.back L ⁻¹' D) = D := by
  ext z
  simp only [pulled,mem_preimage,Dilation.back,inv_smul_smul₀ p.ne']

theorem back_pulled (p : 0 < L) (D : Set Space) :
    Dilation.back L ⁻¹' pulled L D = D := by
  ext z
  simp only [pulled,mem_preimage,Dilation.back,smul_inv_smul₀ p.ne']

theorem sweep_pull (p : 0 < L) (e : Cuts.Sweep D E S) :
    Cuts.Sweep (pulled L D) (pulled L E) (pulled L S) := by
  obtain ⟨r,h,rfl⟩ := e
  refine ⟨r/L,div_nonneg h p.le,?_⟩
  ext z
  simp only [pulled,mem_preimage,mem_union,mem_inter_iff,mem_ball_zero_iff,
    norm_smul,Real.norm_of_nonneg p.le,lt_div_iff₀' p]

theorem Swept.pull (p : 0 < L)
    (e : Swept (Dilation.back L ⁻¹' A) (Dilation.back L ⁻¹' O)
      E (Dilation.back L ⁻¹' B) S) : Swept A O (pulled L E) B (pulled L S) := by
  rcases e with (h|h)|h|h
  · exact Or.inl (Or.inl (by simpa only [pulled_back p,show pulled L ∅ = ∅ by rfl] using sweep_pull p h))
  · exact Or.inl (Or.inr (by simpa only [pulled_back p] using sweep_pull p h))
  · exact Or.inr (Or.inl (by simpa only [pulled_back p] using sweep_pull p h))
  exact Or.inr (Or.inr (by simpa only [pulled_back p] using sweep_pull p h))

/-- Even the last sweep has a uniform constant after restriction to
the occupied plasma. No regularity constant on the exterior is needed. -/
theorem swept_tube (a : Regular A) (o : Regular O) (b : Regular B)
    (ba : B ⊆ A) (ao : A ⊆ O) :
    ∃ C : ℝ, ∀ {E S : Set Space}, Swept A O E B S → Tube (S ∩ O) C := by
  obtain ⟨ca,ta⟩ := tube_of_regular a
  obtain ⟨co,to'⟩ := tube_of_regular o
  obtain ⟨cb,tb⟩ := tube_of_regular b
  obtain ⟨ce,te⟩ := tube_of_regular Cuts.empty
  obtain ⟨r,s⟩ := o.bd.subset_ball 0
  let R := max 0 r
  have sub : O ⊆ ball (0:Space) R := s.trans (ball_subset_ball (le_max_right ..))
  have p : 0 ≤ R := le_max_left ..
  let m := 6*(R+1)^2*(Real.pi*4/3)
  refine ⟨max (max (ce+(cb+m)) (cb+(ca+m))) (max (ca+(co+m)) co),?_⟩
  rintro E S ((h|h)|h|h)
  · rw [inter_eq_self_of_subset_left ((h.top (empty_subset _)).trans (ba.trans ao))]
    exact (te.sweep tb h (ba.trans (ao.trans sub)) p).mono
      (le_max_of_le_left (le_max_left ..))
  · rw [inter_eq_self_of_subset_left ((h.top ba).trans ao)]
    exact (tb.sweep ta h (ao.trans sub) p).mono (le_max_of_le_left (le_max_right ..))
  · rw [inter_eq_self_of_subset_left (h.top ao)]
    exact (ta.sweep to' h sub p).mono (le_max_of_le_right (le_max_left ..))
  rw [inter_eq_self_of_subset_right h.base]
  exact to'.mono (le_max_of_le_right (le_max_right ..))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
