/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityExtraction

/-! # Lower semicontinuity for a time-dependent reference -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability

variable {X : Type} [MeasurableSpace X] {σ : Measure X} {f h : ℕ → X → ℝ} {g u : X → ℝ}

theorem Paired.sub (w : Paired σ f g) (v : Paired σ h u)
    (sf : ∀ n, MemLp (f n) 2 σ) (sh : ∀ n, MemLp (h n) 2 σ)
    (mg : MemLp g 2 σ) (mu : MemLp u 2 σ) :
    Paired σ (fun n x => f n x - h n x) (fun x => g x - u x) := by
  intro k mk
  have a (r s : X → ℝ) (p : MemLp r 2 σ) (q : MemLp s 2 σ) :
      (∫ x, k x * (r x - s x) ∂σ) = (∫ x, k x * r x ∂σ) - (∫ x, k x * s x ∂σ) := by
    simp only [mul_sub]
    exact integral_sub (mk.integrable_mul p) (mk.integrable_mul q)
  simp_rw [fun n => a _ _ (sf n) (sh n),a _ _ mg mu]
  exact (w _ mk).sub (v _ mk)

/-- Closed balls around a weakly varying reference are preserved when
the errors themselves converge weakly. -/
theorem Paired.square (wk : Paired σ f g)
    (seq : ∀ n, MemLp (f n) 2 σ) (mg : MemLp g 2 σ) {B : ℝ}
    (est : ∀ n, (∫ z, (f n z)^2 ∂σ) ≤ B) :
    (∫ z, (g z)^2 ∂σ) ≤ B := by
  have p : 0 ≤ ∫ z, (g z)^2 ∂σ := integral_nonneg fun _ => sq_nonneg _
  have a : 0 ≤ B := (integral_nonneg (μ:=σ) fun z => sq_nonneg (f 0 z)).trans (est 0)
  have l := (wk g mg).pow 2
  simp only [← pow_two] at l
  have e := le_of_tendsto l <| Eventually.of_forall fun n =>
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq mg (seq n)).trans
      (mul_le_mul_of_nonneg_left (est n) p)
  nlinarith

theorem paired_of_bounded [IsFiniteMeasure σ] {C : ℝ} (m : ∀ n, Measurable (f n))
    (b : ∀ n x, ‖f n x‖ ≤ C) (l : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Paired σ f g := by
  intro w mw
  exact tendsto_integral_of_dominated_convergence (fun x => ‖w x‖*C)
    (fun n => mw.aestronglyMeasurable.mul (m n).aestronglyMeasurable)
    ((mw.integrable (by norm_num)).norm.mul_const C)
    (fun n => ae_of_all _ fun x => (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (b n x) (norm_nonneg _)))
    (ae_of_all _ fun x => (l x).const_mul _)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
