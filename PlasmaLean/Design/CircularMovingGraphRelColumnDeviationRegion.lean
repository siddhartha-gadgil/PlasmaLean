/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDeviation

/-! # Weighted discrepancy bounds on finite tubes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
variable {s : Sensors} {P : Parameters} {ι : ℕ → ℕ} {V : ℕ → ℝ × Space → Cell}
    {v : ℝ × Space → Cell} {U : ℝ → Cell} {ψ : ℝ × Space → ℝ}

theorem tube_lower (h : RegionalLimit (tube A b) P s L V v) (mon : StrictMono ι)
    (cu : Continuous U) (c : Continuous ψ) (nn : ∀ x, 0 ≤ ψ x)
    {M : ℕ → ℝ} {W : ℝ} (lim : Tendsto M atTop (𝓝 W))
    (bound : ∀ᶠ n in atTop,
      (∫ x, ‖V (ι n) x - U x.1‖ * ψ x ∂tube A b) ≤ M n) :
    (∫ x, ‖v x - U x.1‖ * ψ x ∂tube A b) ≤ W := by
  let d (n : ℕ) (x : ℝ × Space) := min ‖V (ι n) x - U x.1‖ ‖v x - U x.1‖ * ψ x
  have m := (cu.comp (continuous_fst (Y:=Space))).aestronglyMeasurable (μ:=tube A b)
  have a (n) : AEStronglyMeasurable (d n) (tube A b) :=
    ((continuous_min.comp_aestronglyMeasurable (((h.seq (ι n)).sub m).norm.prodMk (h.limit.sub m).norm))).mul c.aestronglyMeasurable
  have k (n x) : ‖d n x‖ ≤ ‖v x - U x.1‖ * ψ x := by
    have := nn x
    rw [Real.norm_of_nonneg (show 0 ≤ d n x by unfold d; positivity)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) this
  have i := tube_cost h.limit h.states.2 cu c
  have j : Tendsto (fun n => ∫ x, d n x ∂tube A b) atTop
      (𝓝 (∫ x, ‖v x - U x.1‖ * ψ x ∂tube A b)) := by
    apply tendsto_integral_of_dominated_convergence _ a i (fun n => ae_of_all _ (k n))
    filter_upwards [h.cells] with x hx
    exact ((cell_min hx (U x.1)).comp mon.tendsto_atTop).mul_const (ψ x)
  apply le_of_tendsto_of_tendsto j lim
  filter_upwards [bound] with n hn
  apply le_trans _ hn
  exact integral_mono (i.mono' (a n) (ae_of_all _ (k n)))
    (tube_cost (h.seq (ι n)) (h.states.1 _) cu c)
    (fun x => mul_le_mul_of_nonneg_right (min_le_left _ _) (nn x))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
