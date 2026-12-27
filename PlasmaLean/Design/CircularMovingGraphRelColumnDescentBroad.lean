/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentBroadMean

/-! # Large-ball identification of the full limiting momentum laws -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T C b L : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}

theorem Symmetric.slots_ball (h : Symmetric T b L g)
    (m : ∀ i, Measurable (Function.uncurry (g i))) :
    ∀ᵐ u ∂strip T, ‖u.2‖ ≤ b → |u.2 2| ≤ b-2 →
      ∀ i, linePhase b g i (u.1,u.2 2) =ᵐ[Average.ν L] g i (WithLp.toLp 2 u) := by
  have f (i : Fin 6) : ∀ᵐ u ∂(strip T).prod (Average.ν L),
      ‖u.1.2‖ ≤ b → |u.1.2 2| ≤ b-2 →
      linePhase b g i (u.1.1,u.1.2 2) u.2 = g i (WithLp.toLp 2 u.1) u.2 :=
    (swap_pair _ _ _).quasiMeasurePreserving.ae ((h.flat i).descend_ball (slice_meas (m i)))
  filter_upwards [Measure.ae_ae_of_ae_prod (ae_all_iff.mpr f)] with u a c j i
  exact a.mono fun _ v => v i c j

/-- The tangent radius costs no buffer. Only the distance between
the axial coordinate and the poles is needed for the one-disk average. -/
theorem Symmetric.cells_ball (h : Symmetric T b L g)
    (m : ∀ i, Pulse.LimitBox C (g i)) :
    ∀ᵐ u ∂strip T, ‖u.2‖ ≤ b → |u.2 2| ≤ b-2 →
      cellsOf L (linePhase b g) (u.1,u.2 2) = cellsOf L g (WithLp.toLp 2 u) := by
  filter_upwards [h.slots_ball (fun i => (m i).1)] with u d a k
  have e := (linePhase_box (b:=b) m).data (u.1,u.2 2) L
  symm
  apply cellOf_eq
  · intro i
    filter_upwards [ae_restrict_of_ae (species_ae e i),ae_restrict_mem measurableSet_closedBall,
      d a k i] with p j v r
    rw [j,crop,indicator_of_mem (show (i,p) ∈ allSlots L from ⟨mem_univ _,v⟩)]
    exact r.symm
  filter_upwards [e] with y j l
  rw [j,crop,indicator_of_notMem (show y ∉ allSlots L from fun u => l u.2)]

/-- Equality of all six momentum distributions throughout the central
ball, on a common set of full spacetime measure. -/
theorem Symmetric.broad (h : Symmetric T b L g)
    (m : ∀ i, Pulse.LimitBox C (g i)) :
    ∀ᵐ u ∂strip T, ‖u.2‖ ≤ b-2 →
      cellsOf L (linePhase b g) (u.1,u.2 2) = cellsOf L g (WithLp.toLp 2 u) := by
  filter_upwards [h.cells_ball m] with u j a
  apply j (by linarith)
  exact (PiLp.norm_apply_le u.2 2).trans a

/-- With exterior vacuum the equality extends even to the two polar
caps, including the boundary of the original symmetry ball. -/
theorem Symmetric.whole_ball (h : Symmetric T b L g)
    (m : ∀ i, Pulse.LimitBox C (g i))
    (v : ∀ᵐ u ∂strip T, b-2 < |u.2 2| → cellsOf L g (WithLp.toLp 2 u) = 0) :
    ∀ᵐ u ∂strip T, ‖u.2‖ ≤ b →
      cellsOf L (linePhase b g) (u.1,u.2 2) = cellsOf L g (WithLp.toLp 2 u) := by
  filter_upwards [h.cells_ball m,v] with u j k a
  rcases le_or_gt |u.2 2| (b-2) with l | l
  · exact j a l
  exact (linePhase_zero (z:=(u.1,u.2 2)) l).trans (k l).symm

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
