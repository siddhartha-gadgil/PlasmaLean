/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCausalTransport
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinEquation

/-! # Causal time smoothing of traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped Convolution
open scoped RealInnerProductSpace ContDiff
open WeakSpin

theorem Recovers.small {T : ℝ} {S : Set Y} {U : ℕ → ℝ → Y → ℝ} {F : ℝ → Y → ℝ}
    (h : Recovers T S U F) : SmallL1 (zone T S) (fun n z => U n z.1 z.2 - F z.1 z.2) := by
  unfold zone
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ⟨fun n => (h.approx n).sub h.target,h.limit⟩

theorem restrict {T A : ℝ} {S : Set Y} {F : ℕ → ℝ × Y → ℝ}
    (h : SmallL1 (zone T S) F) (p : A ≤ T) : SmallL1 (zone A S) F := by
  have l : zone A S ≤ zone T S := by
    unfold zone
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right p) Subset.rfl) le_rfl
  exact ⟨fun n => (h.finite n).mono_measure l,
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun n => integral_mono_measure l (ae_of_all _ fun _ => abs_nonneg _) (h.finite n).abs) h.limit⟩


open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b κ : ℝ}

variable {ks : ℕ → ℝ} {S : Set Y} {v : Y → Y}

/-- Pointwise residual using the actual derivatives of the joint smoothing. -/
def residual (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b κ : ℝ) (z : ℝ × Y) :=
  let U := profile r i a b κ
  deriv (fun t => U t z.2) z.1 +
    fderiv ℝ (U z.1) z.2 (speciesFlow r i z.1 z.2) -
    α / ‖z.2.2‖^3 * angular (U z.1) z.2 - slice (Q i) z.1 z.2

theorem residual_recovery (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α / s^3)
    (pa : 0 < a) (pb : 0 < b) (p : ∀ n, 0 < ks n)
    (lim : Tendsto ks atTop (𝓝 0)) (k : IsCompact S) (low : ∀ y ∈ S, 2*b ≤ ‖y.2‖) :
    SmallL1 (zone T S) (fun n z =>
      residual r Q i α a b (ks n) z - defect r Q i α a b z) := by
  have h := (time_recovery r src i law pa pb p lim k low).add
    (transport_recovery r i pa pb p lim k)
  have c := (softRate_smooth (-α) b).continuous.comp (continuous_snd (X:=ℝ) (Y:=Space))
  have u := (angular_recovery r i pa pb p lim k).mul k (Confined.spatial c)
  apply (h.add u).small.congr
  intro n
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem k.measurableSet)]
    with z hz
  have e := softRate_eq (-α) pb (show b ≤ ‖z.2.2‖ by linarith [low _ hz])
  simp only [Function.comp_apply,e,residual,defect,neg_div]
  ring

theorem phase_recovery (i : Fin 6) (k : IsCompact S) (b : ScalePath) :
    SmallL1 (zone T S) (fun n z => averaged r i (b.a n*b.δ n) (b.δ n) z.1 z.2 -
      speciesPhase r i z.1 z.2) := by
  refine WeakSpin.small (F:=fun n t y => averaged r i (b.a n*b.δ n) (b.δ n) t y - speciesPhase r i t y)
    k (fun n => (confined_average r i (mul_pos (b.window n).1 (b.positive n))
      (b.positive n)).sub (confined_phase r i)) ?_
  simpa only [pow_one,averaged,ScalePath.k] using b.phase r i k (Or.inl rfl)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Causal
