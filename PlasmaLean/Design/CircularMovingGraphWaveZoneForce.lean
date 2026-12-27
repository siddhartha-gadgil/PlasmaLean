/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneTransport

/-! # Capped current in the full Hilbert space of kinetic deviations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {P : Type} [MeasurableSpace P] {μ ν : Measure P}
  [SFinite μ] [IsFiniteMeasure ν] {k : MaxwellGroup.Kernel} {h B K : ℝ} {a : Space}
  {V : P → Fiber} {J : Current}

theorem defect_bound (l : ν ≤ μ) (u : PhaseL2 μ) (a : Space) (r : ℝ) :
    defect ν u a r ≤ ‖restrictBall a r u‖ := by
  rw [restricted_defect,defect,defect]
  apply Real.sqrt_le_sqrt
  have i := (Lp.memLp u).integrable_sq
  have j := ((Lp.memLp u).mono_measure (Measure.prod_mono (le_refl _) l)).integrable_sq
  refine integral_mono_ae j.integral_prod_left.integrableOn i.integral_prod_left.integrableOn ?_
  filter_upwards [ae_restrict_of_ae i.prod_right_ae] with x m
  exact integral_mono_measure l (ae_of_all _ fun _ => sq_nonneg _) m

theorem CurrentLaw.full (u : PhaseL2 μ) (d : CurrentLaw ν V u J B) (l : ν ≤ μ)
    (m : Mollifier k h) (j : √(B^2 * ν.real univ) ≤ K) (a : Space) (r : ℝ) :
    ‖localization a r (-k.source J)‖ ≤ K * ‖restrictBall a (r+h) u‖ :=
  (d.bound_force m a r).trans (mul_le_mul j (defect_bound l u a _)
    (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans j))

omit [SFinite μ] in
theorem bigger (a : Space) {r s : ℝ} (l : r ≤ s) (u : PhaseL2 μ) :
    ‖restrictBall a r u‖ ≤ ‖restrictBall a s u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [restricted_sq,restricted_sq]
  exact integral_mono_measure (Measure.restrict_mono
    (Set.prod_mono (ball_subset_ball l) Subset.rfl) le_rfl) (ae_of_all _ fun _ => sq_nonneg _)
    (Lp.memLp u).integrable_sq.integrableOn

theorem observe_norm (m : Mollifier k h) (a : Space) (r : ℝ) (u : State) :
    √(∫ y in ball a r, ‖k.observe u y‖^2) ≤ ‖localization a (r+h) u‖ :=
  (Real.sqrt_le_sqrt (m.observe a r u)).trans_eq (Real.sqrt_sq (norm_nonneg _))

omit [SFinite μ] in
theorem source_bound (m : Mollifier k h) (p : 0 ≤ h) (l : 0 ≤ K)
    {s u : PhaseL2 μ} {U : State} {r : ℝ}
    (q : ‖restrictBall a r s‖ ≤ K*(‖restrictBall a r u‖ +
      √(∫ y in ball a r, ‖k.observe U y‖^2))) :
    ‖restrictBall a r s‖ ≤ K*(‖restrictBall a (r+h) u‖ + ‖localization a (r+h) U‖) :=
  q.trans (mul_le_mul_of_nonneg_left
    (add_le_add (bigger _ (le_add_of_nonneg_right p) _) (observe_norm m a r U)) l)

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
