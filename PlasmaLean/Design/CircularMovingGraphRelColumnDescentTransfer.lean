/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDescentCells

/-! # Descent of arbitrary cell constraints including full stop conditions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone
open Kernel.Local.Reaction
namespace Column

variable {T C b L : ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {P : Parameters} {s : Transfer.Sensors}

/-- Arbitrary properties of the distribution descend to the line, as
long as they hold on the cylinder and for the added exterior vacuum. -/
theorem Symmetric.transfer (h : Symmetric T b L g) (m : ∀ i, Pulse.LimitBox C (g i))
    {p : ℝ × ℝ → Cell → Prop} (off : ∀ z, b-2 < |z.2| → p z 0)
    (j : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)).prod (volume : Measure Space),
      Cylinder b u.2 → p (u.1,u.2 2) (cellsOf L g (WithLp.toLp 2 u))) :
    ∀ᵐ z ∂Planar.slab T, p z (cellsOf L (linePhase b g) z) := by
  have a := (cylinder_preserving T).quasiMeasurePreserving.ae (j.and (h.cells m))
  have d : (ae (volume.restrict (ball (0:Tangent) 1))).NeBot := by
    rw [ae_neBot,Ne,Measure.restrict_eq_zero]
    exact (measure_ball_pos volume _ zero_lt_one).ne'
  filter_upwards [Measure.ae_ae_of_ae_prod a] with z k
  by_cases v : |z.2| ≤ b-2
  · obtain ⟨y,u,w⟩ := ((ae_restrict_of_ae k).and (ae_restrict_mem
      (measurableSet_ball (x:=(0:Tangent)) (ε:=1)))).exists
    have t : Cylinder b (stack y z.2) :=
      ⟨by rw [lateral_stack]; exact (mem_ball_zero_iff.mp w).le,v⟩
    exact (show cellsOf L (linePhase b g) z =
      cellsOf L g (WithLp.toLp 2 (z.1,stack y z.2)) from u.2 t).symm ▸ u.1 t
  rw [linePhase_zero (not_le.mp v)]
  exact off _ (not_le.mp v)

theorem zero_stopped (P : Parameters) (s : Transfer.Sensors) (L : ℝ) :
    StoppedCell P s L 0 := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y h
    rw [h,Pi.zero_apply]
    exact ⟨le_rfl,s.v.mp⟩
  · filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y h _
    rw [h,Pi.zero_apply]
    exact ⟨le_rfl,P.hA⟩
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with _ h _
  exact h

theorem Symmetric.stopped (h : Symmetric T b L g) (m : ∀ i, Pulse.LimitBox C (g i))
    (q : ∀ᵐ x ∂volume.restrict (Pulse.slab T), StoppedCell P s L (cellsOf L g x)) :
    ∀ᵐ z ∂Planar.slab T, StoppedCell P s L (cellsOf L (linePhase b g) z) := by
  refine h.transfer m (p:=fun _ => StoppedCell P s L) (fun _ _ => zero_stopped P s L) ?_
  filter_upwards [slab_cartesian q] with _ d _
  exact d

/-- A stopped 3D phase gives exactly the phase and fuel hypotheses
of the one-dimensional kinetic balance. No lower density bound is needed. -/
theorem Symmetric.bounds (h : Symmetric T b L g) (m : ∀ i, Pulse.LimitBox C (g i))
    (q : ∀ᵐ x ∂volume.restrict (Pulse.slab T), StoppedCell P s L (cellsOf L g x))
    {u₀ : ℝ → Cell} (l : ∀ᵐ z, Planar.Kinetic.Supported L (u₀ z)) :
    Planar.Kinetic.Bounds T C L P u₀ (linePhase b g) :=
  ⟨linePhase_box m,(h.stopped m q).mono fun _ e => e.fuel,l⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
