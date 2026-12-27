/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestMomentum

/-! # Using the vacuum exterior to extend the central identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T L C b : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {G : Fin 6 → ℝ × ℝ → Space → ℝ}

/-- The distribution is the full momentum law on the disk throughout
the normal line. Equality is to the same representative for all observables. -/
def OnDisk (T L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (G : Fin 6 → ℝ × ℝ → Space → ℝ) :=
  ∀ᵐ u ∂strip T, ‖lateral u.2‖ ≤ 1 →
    cellsOf L g (WithLp.toLp 2 u) = cellsOf L G (u.1,u.2 2)

theorem Symmetric.onDisk (h : Symmetric T b L g)
    (m : ∀ i, Pulse.LimitBox C (g i))
    (off : ∀ᵐ u ∂strip T, ‖lateral u.2‖ ≤ 1 → b-2 < |u.2 2| →
      cellsOf L g (WithLp.toLp 2 u) = 0) :
    OnDisk T L g (linePhase b g) := by
  filter_upwards [off,h.cells m] with u a d l
  rcases le_or_gt |u.2 2| (b-2) with v | v
  · exact (d ⟨l,v⟩).symm
  exact (a l v).trans (linePhase_zero (b:=b) (z:=(u.1,u.2 2)) v).symm

theorem OnDisk.pairs (d : OnDisk T L g G) :
    ∀ᵐ z ∂Planar.slab T, ∀ᵐ v : Tangent, ‖v‖ ≤ 1 →
      cellsOf L g (WithLp.toLp 2 (liftPoint (z,v))) = cellsOf L G z ∧
      cellsOf L g (WithLp.toLp 2 (liftPoint (z,-v))) = cellsOf L G z := by
  have h := Measure.ae_ae_of_ae_prod ((strip_proj T).quasiMeasurePreserving.ae d)
  filter_upwards [h] with z a
  filter_upwards [a,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae a]
    with v e k l
  exact ⟨e (by change ‖lateral (stack v z.2)‖ ≤ 1; rwa [lateral_stack]),
    k (by change ‖lateral (stack (-v) z.2)‖ ≤ 1; rwa [lateral_stack,norm_neg])⟩

theorem diskBump_off {v : Tangent} (d : 1 < ‖v‖) : diskBump.normed volume v = 0 := by
  by_contra h
  have m : v ∈ Function.support (diskBump.normed volume) := h
  rw [diskBump.support_normed_eq,mem_ball_zero_iff] at m
  exact (not_lt_of_ge d.le) m

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
