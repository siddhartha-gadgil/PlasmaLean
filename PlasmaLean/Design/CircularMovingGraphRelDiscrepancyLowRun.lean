/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLaunchGeometry
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSolution
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells

/-! # Lifting physical cells into oriented coordinates -/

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
theorem late_low (length : T ≤ 10) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂Species.ν,
      referenceCap e M P D 10 par < ‖y.2.2‖ → r.f ((r.z ∘ r.φ) n) t y = 0 := by
  have pd := (norm_nonneg _).trans (r.bd 0)
  have pk := (norm_nonneg _).trans (r.solution.controlled 0 ⟨le_rfl,r.pt.le⟩ 0)
  filter_upwards [r.late] with n hn t ht
  filter_upwards [(hn t ht).2] with y j high
  apply j
  intro mem
  have le : P+‖charges e‖*(D+drivenEnvelope e M P D T par+1)*t ≤
      P+‖charges e‖*(D+drivenEnvelope e M P D T par+1)*T := by gcongr; exact ht.2
  apply high.not_ge
  refine le_trans ?_ (cap_le r.pt length pd)
  unfold referenceCap
  exact (mem_closedBall_zero_iff.mp mem).trans
    ((le.trans (le_max_right _ _)).trans (lt_add_one _).le)

theorem late_rep (length : T ≤ 10) (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᶠ n in atTop, ∀ᵐ p : Space,
      referenceCap e M P D 10 par < ‖p‖ →
      centered r.F (fun _ => 0) r.z i (r.φ n) (WithLp.toLp 2 (t,x)) p = 0 := by
  let a := r.z ∘ r.φ
  have j : ∀ᶠ n in atTop, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space, ∀ᵐ p : Space,
      referenceCap e M P D 10 par < ‖p‖ →
      centered r.F (fun _ => 0) r.z i (r.φ n) (WithLp.toLp 2 (t,x)) p = 0 := by
    filter_upwards [late_low r length,r.full] with n cost stop
    have u := r.sample.represents i (a n)
    rw [show r.t (a n) = T from stop.1] at u
    filter_upwards [u,ae_restrict_mem measurableSet_Ioc] with t ht tm
    filter_upwards [ht,Measure.ae_ae_of_ae_prod (cost t (Ioc_subset_Icc_self tm))] with x hx h
    filter_upwards [hx,species_ae h i] with p hp k h'
    simp only [centered,Pulse.move,show Pulse.offset 0 = 0 from rfl,add_zero]
    exact hp.trans (k h')
  obtain ⟨N,h⟩ := eventually_atTop.1 j
  filter_upwards [ae_all_iff.mpr (fun n : Set.Ici N => h n n.property)] with t ht
  filter_upwards [ae_all_iff.mpr ht] with x hx
  exact eventually_atTop.2 ⟨N,fun n hn => hx ⟨n,hn⟩⟩

end Coordinates
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Sheet
