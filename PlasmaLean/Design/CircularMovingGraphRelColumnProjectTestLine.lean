/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnProjectTestVacuum

/-! # Weak kinetic projection from the full central cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {G : Fin 6 → ℝ × ℝ → Space → ℝ}

theorem lift_axis (z : ℝ × ℝ) (v : Tangent) :
    ((liftPoint (z,v)).1,(liftPoint (z,v)).2 2) = z := rfl

/-- A one-dimensional weak equation for exactly the same charged and
neutral distributions on the disk. The compact product-test assumption
in three dimensions gives every compact momentum probe and every C¹
spacetime test with bounded spatial support on the pulse. -/
theorem Tested3.line (h : Tested3 T e L d P ν E B u₀ g) (p : 0 ≤ T) (w : OnDisk T L g G) :
    Kinetic.Tested T e L d P ν E B u₀ G := by
  intro f hf φ a b r m l
  obtain ⟨F,c,k,q⟩ := scalar_compact r m
  have z : ∀ x, liftScalar F (T,x) = 0 := by
    intro x
    rw [liftScalar,q _ (show T ∈ Icc 0 T from ⟨p,le_rfl⟩),l,mul_zero]
  have j := h f hf _ (liftScalar_cont c) (liftScalar_support k) z liftScalar_inside
  apply j.project
  · filter_upwards [w.pairs,Line.slab_interior T] with y u s
    filter_upwards [u] with v i
    simp only [lift_axis]
    rcases le_or_gt ‖v‖ 1 with t | t
    · rw [(i t).1,(i t).2]
      exact transport_pair hf _ _ _ _ _ c r q s v
    rw [transport_off _ _ _ _ _ _ _ _ t,
      transport_off _ _ _ _ _ _ _ _ (show 1 < ‖-v‖ by rwa [norm_neg]),
      diskBump_off t]
    ring
  · filter_upwards with y
    filter_upwards with v
    simp only [liftScalar,lateral_stack,stack_axis,diskBump.normed_neg,
      q (0,y) (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,p⟩)]
    ring
  filter_upwards [w.pairs,Line.slab_interior T] with y u s
  filter_upwards [u] with v i
  rw [liftScalar_apply,liftScalar_apply,diskBump.normed_neg,q _ (Ioo_subset_Icc_self s)]
  rcases le_or_gt ‖v‖ 1 with t | t
  · rw [(i t).1,(i t).2]
    ring
  rw [diskBump_off t]
  ring

/-- Local tangential translation symmetry plus an exterior vacuum
is enough for projection on the whole line. -/
theorem Tested3.project (h : Tested3 T e L d P ν E B u₀ g) (p : 0 ≤ T)
    (s : Symmetric T b L g) (m : ∀ i, Pulse.LimitBox C (g i))
    (off : ∀ᵐ u ∂strip T, ‖lateral u.2‖ ≤ 1 → b-2 < |u.2 2| →
      cellsOf L g (WithLp.toLp 2 u) = 0) :
    Kinetic.Tested T e L d P ν E B u₀ (linePhase b g) :=
  h.line p (s.onDisk m off)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
