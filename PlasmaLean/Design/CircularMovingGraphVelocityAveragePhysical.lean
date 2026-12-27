/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageTail
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Strong convergence of physical averages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology

open Filter Topology

open FourierTransform
open scoped SchwartzMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fourier_ae {g : E → ℂ} (i : Integrable g) (l : MemLp g 2) :
    ⇑(𝓕 (l.toLp g) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕 g := by
  have cg : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    continuous_fourierChar (innerSL ℝ).continuous₂ i
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) cg.locallyIntegrable ?_
  intro a ca ka
  let w := (ka.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ca)
  have eq := congrArg (fun f : 𝓢'(E,ℂ) => f w) (Lp.fourier_toTemperedDistribution_eq (l.toLp g))
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at eq
  have b : (∫ x, 𝓕 w x • g x) = ∫ x, w x • 𝓕 g x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      continuous_fourierChar continuous_inner (w.integrable (μ := volume)) i
  have r : (∫ x, 𝓕 w x • l.toLp g x) = ∫ x, 𝓕 w x • g x :=
    integral_congr_ae (l.coeFn_toLp.mono fun x hx => congrArg (fun z : ℂ => 𝓕 w x • z) hx)
  rw [r] at eq
  change (∫ x, 𝓕 w x • g x) = ∫ x, w x • 𝓕 g x at b
  have u : ∀ x (z : ℂ), w x • z = a x • z := fun x z => by
    change (a x : ℂ) * z = _
    rw [Complex.real_smul]
  simp_rw [u] at eq b
  exact eq.symm.trans b

private theorem sq_eq (g : Lp ℂ 2 (volume : Measure E)) :
    ‖g‖^2 = ∫ x, ‖g x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem parseval {g : E → ℂ} (i : Integrable g) (l : MemLp g 2) :
    (∫ x, ‖g x‖^2) = ∫ x, ‖𝓕 g x‖^2 := by
  have b : ‖l.toLp g‖^2 = ∫ x, ‖g x‖^2 :=
    (sq_eq _).trans (integral_congr_ae (l.coeFn_toLp.mono fun _ h =>
      congrArg (fun z : ℂ => ‖z‖^2) h))
  rw [← b,← Lp.norm_fourier_eq,sq_eq]
  exact integral_congr_ae ((fourier_ae i l).mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)

/-- Averaging compactness applied to the differences between a sequence and a weak limit.
The unaveraged Fourier modes and their distributional streaming sources have a joint L²
budget. The physical observables are uniformly in L¹ and converge weakly against waves. -/
theorem physical {m P : ℝ} {φ : Space → ℝ} {τ : E → ℝ} {k : E → Space}
    (c : ContDiff ℝ ∞ φ) (hm : 0 < m) (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    {f : ℕ → E → Space → ℂ} {A : ℕ → E → ℝ} {G : ℕ → E → ℂ}
    (g : ∀ n, ∀ᵐ x ∂volume, 𝓕 (G n) x = mode P φ (f n x) ∧
      MemLp (f n x) 2 (volume.restrict (closedBall 0 P)) ∧
      Source m P (τ x) (k x) φ (f n x) (A n x))
    (i : ∀ n, Integrable (cost P (f n) (A n)))
    {M B : ℝ} (bd : ∀ n, (∫ x, cost P (f n) (A n) x) ≤ M)
    (l : ∀ n, MemLp (G n) 2) (lg : ∀ n, Integrable (G n))
    (dom : ∀ n, (∫ x, ‖G n x‖) ≤ B)
    (lim : ∀ x, Tendsto (fun n => 𝓕 (G n) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖G n x‖^2) atTop (𝓝 0) := by
  simp_rw [fun n => parseval (lg n) (l n)]
  exact strong c hm freq (F := fun n => 𝓕 (G n)) g i bd
    (fun n => (Lp.memLp _).ae_eq (fourier_ae (lg n) (l n)))
    (fun n => Eventually.of_forall fun x => (norm_fourier_le_integral_norm _ x).trans (dom n))
    (Eventually.of_forall lim)
