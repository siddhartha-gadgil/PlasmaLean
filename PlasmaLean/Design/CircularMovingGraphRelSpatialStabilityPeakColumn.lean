/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPass
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLowPhase

/-! # Planar physical cutoffs from jump size alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer Flight Flight.Species
open scoped ENNReal
open scoped RealInnerProductSpace ContDiff
open Average (Spacetime)
open Change
namespace Coordinates

variable
    {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}


open GraphMetric.SheetRun

variable (f : Fits l M P) (j : Fits r₀ M P) {K : ℝ} {b : Space} (h : ∀ x, ‖H x - b‖ ≤ K)
include f j h

theorem centered_late (length : T ≤ 10) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂Species.ν,
      referenceCap e M P K 10 par < ‖y.2.2‖ → r.f ((r.z ∘ r.φ) n) t y = 0 := by
  have pd := (norm_nonneg _).trans (h 0)
  have pk := (norm_nonneg _).trans (r.offset_driven f j h 0 ⟨le_rfl,r.pt.le⟩ 0)
  filter_upwards [r.offset_late f j h] with n hn t ht
  filter_upwards [(hn t ht).2] with y j high
  apply j
  intro mem
  have le : P+‖charges e‖*(K+drivenEnvelope e M P K T par+1)*t ≤
      P+‖charges e‖*(K+drivenEnvelope e M P K T par+1)*T := by gcongr; exact ht.2
  apply high.not_ge
  refine le_trans ?_ (cap_le r.pt length pd)
  unfold referenceCap
  exact (mem_closedBall_zero_iff.mp mem).trans
    ((le.trans (le_max_right _ _)).trans (lt_add_one _).le)


/-- The same physical cutoff is valid in every orientation, however
large the common tangential magnetic field may be. -/
theorem centered_phase (c : Coordinates) (length : T ≤ 10) (i : Fin 6) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), ∀ᵐ p : Space,
      referenceCap e M P K 10 par < ‖p‖ → c.phase r i x p = 0 :=
  sample_off_slab r (centered_late r f j h length) c i

omit h in
theorem jump_phase (c : Coordinates) (length : T ≤ 10) {X Y : Space}
    (step : ∀ x, H x = X ∨ H x = Y) (i : Fin 6) :
    ∀ᵐ x ∂volume.restrict (Pulse.slab T), ∀ᵐ p : Space,
      referenceCap e M P (‖X-Y‖/2) 10 par < ‖p‖ → c.phase r i x p = 0 :=
  centered_phase r f j (Kinetic.half_jump X Y H r.incident.1 step).2 c length i

end Coordinates
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
