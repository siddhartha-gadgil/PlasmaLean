/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKineticMoving

/-! # Product tests for local three-dimensional kinetic limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open Kernel.Local.Reaction Planar
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {T e L b : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × Space → Space} {u₀ : Space → Cell} {g : Fin 6 → Spacetime → Space → ℝ}
    {ψ : ℝ × Space → ℝ} {f : Species.Momentum → ℝ}
variable {s : Rel.Transfer.Sensors}

theorem scaled_limit {X : Type} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℝ} {a : ℕ → X → ℝ} {B : X → ℝ} {ε : ℕ → ℝ}
    (j : Integrable B μ) (l : Tendsto ε atTop (𝓝 0))
    (i : ∀ n, Integrable (a n) μ)
    (r : ∀ n, ∀ᵐ x ∂μ, ‖a n x - h x‖ ≤ ε n * B x) :
    Integrable h μ ∧ Tendsto (fun n => ∫ x, a n x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) := by
  have c : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (h x)) := by
    filter_upwards [ae_all_iff.mpr r] with x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) hx (by simpa using l.mul_const (B x))
  have m := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (i n).aestronglyMeasurable) c
  have d : Integrable h μ := by
    refine ((i 0).norm.add (j.const_mul (ε 0))).mono' m ?_
    filter_upwards [r 0] with x hx
    exact (norm_le_norm_add_norm_sub (a 0 x) (h x)).trans
      (add_le_add le_rfl hx)
  refine ⟨d,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun n => ε n * ∫ x, B x ∂μ)
    (fun n => ?_) (by simpa using l.mul_const (∫ x, B x ∂μ))
  rw [← integral_sub (i n) d,← integral_const_mul]
  exact norm_integral_le_of_norm_le (j.const_mul _) (r n)

theorem Balance3.closed {k s : TestDomain → ℝ} {i : Space → ℝ}
    {K G : ℕ → TestDomain → ℝ} {I : ℕ → Space → ℝ}
    {U W : TestDomain → ℝ} {V : Space → ℝ} {ε : ℕ → ℝ}
    (u : Integrable U (strip T)) (v : Integrable V) (w : Integrable W (strip T))
    (l : Tendsto ε atTop (𝓝 0)) (a : ∀ n, Balance3 T (K n) (I n) (G n))
    (b : ∀ n, ∀ᵐ x ∂strip T, ‖K n x - k x‖ ≤ ε n * U x)
    (c : ∀ n, ∀ᵐ x, ‖I n x - i x‖ ≤ ε n * V x)
    (d : ∀ n, ∀ᵐ x ∂strip T, ‖G n x - s x‖ ≤ ε n * W x) :
    Balance3 T k i s := by
  obtain ⟨k1,k2⟩ := scaled_limit u l (fun n => (a n).kinetic) b
  obtain ⟨i1,i2⟩ := scaled_limit v l (fun n => (a n).initial) c
  obtain ⟨s1,s2⟩ := scaled_limit w l (fun n => (a n).source) d
  exact ⟨k1,i1,s1,tendsto_nhds_unique k2 ((i2.add s2).congr'
    (Eventually.of_forall fun n => (a n).eq.symm))⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
