/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableSigns

/-! # Strictly positive active lifetimes in arbitrary SI kinetic processes -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

/-- A zero-duration path would have one identical first and last
state, yet the space-time phase marginals separate by the source sign
and by the two endpoints of the pulse. -/
theorem strict_life (g : Gross.Tree.Kinetic.Process D y i P) :
    ∀ᵐ z ∂P, (z first).1 < (z last).1 := by
  have j := enter_positive D y i
  have u := exit_negative D y i
  rw [Gross.Tree.Kinetic.incoming,← g.entries] at j
  rw [Gross.Tree.Kinetic.outgoing,← g.removals] at u
  have m := positiveSide_meas y i
  filter_upwards [g.histories,
    (ae_map_iff (measurable_pi_apply first).aemeasurable m).mp j,
    (ae_map_iff (measurable_pi_apply last).aemeasurable m.compl).mp u] with z h b o
  apply lt_of_le_of_ne h.2.2.1
  intro e
  have k : (z first).1 ∈ I := by
    rw [← h.2.1]
    exact (h.2.2.2.2.2.1 _ first.property).1
  have eq : z first = z last := (h.2.2.2.1 _ ⟨k.1,le_rfl⟩).symm.trans
    (h.2.2.2.2.1 _ ⟨e.ge,k.2⟩)
  exact o (eq ▸ b)

theorem occupied_paths (reg : Cuts.Regular D) (g : Gross.Tree.Kinetic.Process D y i P)
    {K : Set Gross.Tree.Kinetic.State} (k : IsClosed K)
    (o : ∀ᵐ s ∂occupied D y i 0 10, s ∈ K) :
    ∀ᵐ z ∂P, MapsTo (travel z) (Icc (z first).1 (z last).1) K := by
  let F := Kᶜ.indicator (1 : Gross.Tree.Kinetic.State → ℝ≥0∞)
  have m : Measurable F := measurable_const.indicator k.measurableSet.compl
  have n : (∫⁻ z, SurfaceExit.accrued F (Ioc (0:ℝ) 10) z ∂P) = 0 := by
    rw [SurfaceExit.occupation g measurableSet_Ioc Ioc_subset_Icc_self m,
      ← Gross.Tree.Kinetic.Joint.Renewal.full_occupation reg y i m]
    unfold F
    rw [lintegral_indicator_one k.measurableSet.compl]
    exact ae_iff.mp o
  filter_upwards [g.histories,strict_life g,(lintegral_eq_zero_iff
    (SurfaceExit.accrued_meas m)).mp n] with z h b v
  have u (s : Stamp) : (z s).1 ∈ I := by
    rw [← h.2.1]
    exact (h.2.2.2.2.2.1 _ s.property).1
  refine lifetime_inside k z h.1 (u first).1 (u last).2 b ?_
  have q : Measurable (travel z) := recovered_meas.comp measurable_prodMk_left
  rw [← lintegral_indicator_one (k.measurableSet.compl.preimage q)]
  refine Eq.trans (lintegral_congr ?_) v
  intro s
  by_cases t : travel z s ∈ K <;> simp [F,t]

theorem occupied_entry (reg : Cuts.Regular D) (g : Gross.Tree.Kinetic.Process D y i P)
    {K : Set Gross.Tree.Kinetic.State} (k : IsClosed K)
    (o : ∀ᵐ s ∂occupied D y i 0 10, s ∈ K) :
    ∀ᵐ s ∂incoming D y i 0 10, s ∈ K := by
  rw [Gross.Tree.Kinetic.incoming,← g.entries]
  apply (ae_map_iff (measurable_pi_apply first).aemeasurable k.measurableSet).mpr
  filter_upwards [g.histories,occupied_paths reg g k o] with z h a
  have l : 0 ≤ (z first).1 := by
    rw [← h.2.1]
    exact (h.2.2.2.2.2.1 _ first.property).1.1
  have j := a (left_mem_Icc.mpr h.2.2.1)
  rw [h.2.2.2.1 _ ⟨l,le_rfl⟩] at j
  exact j

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
