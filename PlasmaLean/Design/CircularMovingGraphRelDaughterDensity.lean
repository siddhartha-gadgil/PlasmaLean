/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
public import PlasmaLean.Design.CircularMovingGraphRelDaughterCompression

/-! # Lebesgue densities for the laboratory products -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

variable {out : Space × Space → Direction → Space} {μ ν : Measure Space}
    {f g : Space → ℝ} {c q C : ℝ}

/-- Cutting the draw measure to the accepted region does not change the gain. -/
theorem gain_active (μ ν : Measure Space) (out : Space × Space → Direction → Space)
    (c q : ℝ) (f g : Space → ℝ) :
    gain μ ν (scaledRate c q) out f g =
      Emitter.cloud (((μ.prod ν).prod isotropic).restrict (active c)) (Function.uncurry out)
        (fun y => pairDensity (scaledRate c q) f g y.1) := by
  unfold gain Emitter.cloud
  rw [← withDensity_indicator (active_measurable c)]
  congr 2
  ext y
  by_cases hy : y ∈ active c
  · rw [indicator_of_mem hy]
  · have e : accepted c y.1 = 0 := not_ne_iff.mp hy
    simp [indicator_of_notMem hy,pairDensity,scaledRate,e]

/-- For either physical product, absolute continuity requires no pointwise
bound on the incident densities, even before checking finiteness. -/
theorem Channel.gain_ac (o : Channel out) (hm : μ ≤ volume) (hn : ν ≤ volume)
    (c q : ℝ) (f g : Space → ℝ) : gain μ ν (scaledRate c q) out f g ≪ volume := by
  obtain ⟨C,_,b⟩ := compression
  rw [gain_active,Emitter.cloud]
  exact ((withDensity_absolutelyContinuous _ _).map o.continuous.measurable).trans
    ((Measure.absolutelyContinuous_of_le (b out o hm hn c)).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left _))

/-- The gain is uniformly dominated by a multiple of Lebesgue measure.
All dependence on the incident densities is recorded in the bound on
their product times the physical event rate. -/
theorem Compression.gain_le (r : Compression out C) (o : Channel out)
    (hm : μ ≤ volume) (hn : ν ≤ volume) {K : ℝ} (p : 0 ≤ K)
    (b : ∀ᵐ z ∂μ.prod ν, pairDensity (scaledRate c q) f g z ≤ K) :
    gain μ ν (scaledRate c q) out f g ≤ ENNReal.ofReal (K*C) • volume := by
  rw [gain_active,Emitter.cloud]
  have t : ∀ᵐ y : Draw ∂((μ.prod ν).prod isotropic).restrict (active c),
      ENNReal.ofReal (pairDensity (scaledRate c q) f g y.1) ≤ ENNReal.ofReal K :=
    ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst.ae b).mono
      fun _ h => ENNReal.ofReal_le_ofReal h)
  refine le_trans (Measure.map_mono (withDensity_mono t) o.continuous.measurable) ?_
  rw [withDensity_const,Measure.map_smul _ o.continuous.measurable.aemeasurable,
    ENNReal.ofReal_mul p,← smul_smul]
  exact _root_.smul_le_smul_left _ (r hm hn c)

/-- The constant obtained from the two incident phase boxes is independent
of the choice of the outer cutoff. -/
theorem Compression.gain_box (r : Compression out C) (o : Channel out)
    (hm : μ ≤ volume) (hn : ν ≤ volume)
    (hc : c ∈ Icc (52000:ℝ) 52002) (q : ℝ) {A B : ℝ} (p : 0 ≤ A) (u : 0 ≤ B)
    (a : ∀ᵐ x ∂μ, ‖f x‖ ≤ A) (b : ∀ᵐ x ∂ν, ‖g x‖ ≤ B) :
    gain μ ν (scaledRate c q) out f g ≤
      ENNReal.ofReal (‖q‖ * 16.9 * (A*B) * C) • volume := by
  apply r.gain_le o hm hn (by positivity)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,
    Measure.quasiMeasurePreserving_snd.ae b] with z hz ht
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,pairDensity,norm_mul,norm_mul]
  exact mul_le_mul ((scaledRate_bound hc q).bound z)
    (mul_le_mul hz ht (norm_nonneg _) p) (by positivity) (by positivity)

/-- A measurable laboratory density with respect to ordinary momentum volume. -/
def birthDensity (ρ : Measure Space) (x : Space) := (ρ.rnDeriv volume x).toReal

/-- For finite gains this defines an integrable, nonnegative population. -/
theorem birth_population (ρ : Measure Space) [IsFiniteMeasure ρ] :
    Population volume (birthDensity ρ) :=
  ⟨(Measure.measurable_rnDeriv _ _).ennreal_toReal,
    ae_of_all _ fun _ => ENNReal.toReal_nonneg,Measure.integrable_toReal_rnDeriv⟩

/-- The laboratory density is an exact representative of any absolutely
continuous finite gain, tested against arbitrary momentum functions. -/
theorem birth_test {ρ : Measure Space} [IsFiniteMeasure ρ] (a : ρ ≪ volume)
    (φ : Space → ℝ) :
    (∫ x, birthDensity ρ x * φ x) = ∫ x, φ x ∂ρ :=
  integral_toReal_rnDeriv_mul a

/-- Essential supremum estimate for the canonical representative. -/
theorem birth_bound {ρ : Measure Space} {M : ℝ} (p : 0 ≤ M)
    (h : ρ ≤ ENNReal.ofReal M • volume) :
    ∀ᵐ x, birthDensity ρ x ∈ Icc (0:ℝ) M := by
  filter_upwards [Measure.rnDeriv_le_of_le_smul h] with x hx
  exact ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal p)⟩

/-- Both accepted daughter gains have measurable representatives bounded
everywhere, with one constant uniform over the caps and the two products. -/
theorem gain_densities : ∃ C : ℝ, 0 ≤ C ∧
    ∀ out, Channel out → ∀ {μ ν : Measure Space}, μ ≤ volume → ν ≤ volume →
    ∀ {c q A B : ℝ}, c ∈ Icc (52000:ℝ) 52002 → 0 ≤ A → 0 ≤ B →
    ∀ {f g : Space → ℝ}, (∀ᵐ x ∂μ, ‖f x‖ ≤ A) → (∀ᵐ x ∂ν, ‖g x‖ ≤ B) →
    ∃ u : Space → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧
      (∀ x, u x ≤ ‖q‖ * 16.9 * (A*B) * C) ∧
      gain μ ν (scaledRate c q) out f g = volume.withDensity (fun x => ENNReal.ofReal (u x)) := by
  obtain ⟨C,u,r⟩ := compression
  refine ⟨C,u,?_⟩
  intro out o μ ν hm hn c q A B hc p s f g a b
  exact Measure.exists_eq_withDensity_of_le_smul (by positivity)
    (Compression.gain_box (r out o) o hm hn hc q p s a b)

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
