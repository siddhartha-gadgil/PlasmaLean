/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import PlasmaLean.Design.CircularMovingGraphRelFlight


/-! # Isometric transport on Lp -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Flight
open Set MeasureTheory

open scoped NNReal

open scoped ENNReal Topology
open Filter
namespace Driver
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  (d : Driver E) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
/-- Physical densities pull back by the inverse flow. -/
def transportLp (s t : ℝ) : Lp ℝ p μ →ₗᵢ[ℝ] Lp ℝ p μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (d.preserves μ t s)

theorem transportLp_ae (s t : ℝ) (g : Lp ℝ p μ) :
    ⇑(d.transportLp μ p s t g) =ᵐ[μ] g ∘ d.run t s :=
  Lp.coeFn_compMeasurePreserving g (d.preserves μ t s)

@[simp] theorem transportLp_self (s : ℝ) (g : Lp ℝ p μ) : d.transportLp μ p s s g = g := by
  apply Lp.ext
  exact (d.transportLp_ae μ p s s g).trans (Filter.Eventually.of_forall fun _ => by simp)

@[simp] theorem transportLp_trans (r s t : ℝ) (g : Lp ℝ p μ) :
    d.transportLp μ p s t (d.transportLp μ p r s g) = d.transportLp μ p r t g := by
  apply Lp.ext
  filter_upwards [d.transportLp_ae μ p s t (d.transportLp μ p r s g),d.transportLp_ae μ p r t g,
    (d.preserves μ t s).quasiMeasurePreserving.ae (d.transportLp_ae μ p r s g)]
    with x a b c
  simp only [a,b,Function.comp_apply,c,compose]

theorem transportLp_causal (d' : Driver E) {s t : ℝ} (h : EqOn d.v d'.v (uIcc s t)) :
    d.transportLp μ p s t = d'.transportLp μ p s t := by
  have u : d.run t s = d'.run t s := funext (d.causal d' (by rwa [uIcc_comm]))
  unfold transportLp
  congr 1

/-- Joint strong continuity in both times and the initial density. -/
theorem transportLp_continuous (hp : p ≠ ⊤) :
    Continuous (fun w : ℝ × ℝ × Lp ℝ p μ => d.transportLp μ p w.1 w.2.1 w.2.2) := by
  let g := fun w : ℝ × ℝ × Lp ℝ p μ =>
    (⟨d.run w.2.1 w.1,(d.differentiable _ _).continuous⟩ : C(E,E))
  have cg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (d.smooth.continuous.comp (show Continuous (fun w : (ℝ × ℝ × Lp ℝ p μ) × E =>
      (w.1.2.1,w.2,w.1.1)) by fun_prop))
  exact (continuous_snd.comp continuous_snd).compMeasurePreservingLp cg
    (fun w => d.preserves μ w.2.1 w.1) hp
