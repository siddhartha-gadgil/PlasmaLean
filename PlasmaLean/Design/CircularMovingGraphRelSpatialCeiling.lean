/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialHistory

/-! # A ceiling independent of the device scale and of the selected complete pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}




open Pulse.Spatial

/-- The uniform cap bound propagates to the unsmoothed field, with no
dependence on the dilation, sample, observation volume or representative. -/
theorem CompleteRun.field_ceiling (b : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pt : 0 < T) (pl : Q < L) (h : ∀ i, Measurable (rate i))
    (sg : Pulse.Sample.Singular L rate) (P : Parameters) (N e : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {a : Rel.Kernel.Preparation} {c : ℝ} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
        {P₀ R tol : ℝ} {s : Sensors} (r : CompleteRun v H x y e T pt.le P P₀ R N Q L s rate Λ tol)
        (D : Set Space), ∀ᵐ t ∂volume.restrict (Ioc 0 T),
          Observed.Bound D (H ∘ Dilation.back Λ) K
            (forced (r.run 0).u₀ (fun τ => -r.J τ) t) := by
  obtain ⟨B,_,pb,_,_,k⟩ := StoppedRun.lifetime b wall pt pl h sg P N e
  have pc := b.pos
  refine ⟨max (‖readE‖ * B) (‖readB‖ * B + C₀), by positivity,?_⟩
  filter_upwards [k] with Λ z a c x y P₀ R tol s r D
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have m (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (r.run n).time) (y : Space) :
      ‖(r.k n).observe (r.path n t) y‖ ≤ B := by
    have a := Pulse.Discrepancy.observe_pair (r.k n) (r.run n).pos.le
      (prefixHistory (r.run n).le (r.run n).u) (r.run n).D
      (r.run n).pulse.evolution.field.real (b.background (r.unit n) (r.run n).background) t y
    exact (norm_fst_le _).trans (a.trans ((z (r.unit n) (r.pos n) (r.run n)).2 t ht))
  filter_upwards [r.pass_bound (Ioo_subset_Ico_self ht) m] with x hx _
  exact ⟨le_max_of_le_left ((readE.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))),
    le_max_of_le_right ((norm_add_le _ _).trans
      (add_le_add ((readB.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (b.incident _)))⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
