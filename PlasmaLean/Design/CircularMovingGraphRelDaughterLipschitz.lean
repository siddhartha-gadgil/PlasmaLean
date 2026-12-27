/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDaughterDensity

/-! # Local Lipschitz estimates for the laboratory densities -/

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
    {f g f' g' : Space → ℝ} {c q C : ℝ}

/-- The sign of a measurable difference tests its full integral norm. -/
theorem normOne_test {ρ σ : Measure Space} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (a : ρ ≪ volume) (b : σ ≪ volume) {δ : ℝ}
    (h : ∀ φ : Space → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      ‖(∫ x, φ x ∂ρ) - ∫ x, φ x ∂σ‖ ≤ δ) :
    normOne volume (birthDensity ρ - birthDensity σ) ≤ δ := by
  have i := birth_population ρ
  have j := birth_population σ
  let φ : Space → ℝ := fun x => if birthDensity ρ x ≥ birthDensity σ x then 1 else -1
  have m : Measurable φ :=
    Measurable.ite (measurableSet_le j.meas i.meas) measurable_const measurable_const
  have p : ∀ x, ‖φ x‖ ≤ 1 := fun x => by unfold φ; split <;> simp
  have r {u : Space → ℝ} (k : Integrable u volume) :
      Integrable (fun x => u x * φ x) volume :=
    k.mul_bdd m.aestronglyMeasurable (ae_of_all _ p)
  have e : normOne volume (birthDensity ρ - birthDensity σ) =
      (∫ x, φ x ∂ρ) - ∫ x, φ x ∂σ := by
    rw [← birth_test a,← birth_test b,← integral_sub (r i.finite) (r j.finite)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs,Pi.sub_apply,← sub_mul]
    unfold φ
    split
    · rename_i hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx),mul_one]
    · rename_i hx
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hx)),mul_neg,mul_one]
  rw [e]
  exact (le_abs_self _).trans (h φ m p)

/-- Lipschitz continuity in the two incident L¹ spaces, without any momentum
or density bound on the populations. -/
theorem Channel.lipschitz_one [SFinite μ] [SFinite ν]
    (o : Channel out) (hm : μ ≤ volume) (hn : ν ≤ volume)
    (hc : c ∈ Icc (52000:ℝ) 52002) (hq : 0 ≤ q)
    (i : Population μ f) (j : Population ν g)
    (i' : Population μ f') (j' : Population ν g') :
    normOne volume (birthDensity (gain μ ν (scaledRate c q) out f g) -
      birthDensity (gain μ ν (scaledRate c q) out f' g')) ≤
      pairError μ ν (‖q‖ * 16.9) f g f' g' := by
  have t := scaledRate_bound hc q
  have u : ∀ x, 0 ≤ scaledRate c q x := fun x => mul_nonneg hq (accepted_range hc x).1
  let := t.gain_finite (out := out) i.finite j.finite
  let := t.gain_finite (out := out) i'.finite j'.finite
  exact normOne_test (o.gain_ac hm hn _ _ _ _) (o.gain_ac hm hn _ _ _ _)
    (fun _ => t.gain_lipschitz u i j i' j' o.continuous)

/-- Measure comparison with a bounded-density remainder gives almost
everywhere comparison of the corresponding representatives. -/
theorem density_shift {ρ σ : Measure Space} [IsFiniteMeasure σ] {δ : ℝ}
    (p : 0 ≤ δ) (h : ρ ≤ σ + ENNReal.ofReal δ • volume) :
    ∀ᵐ x, birthDensity ρ x - birthDensity σ x ≤ δ := by
  let τ : Measure Space := ENNReal.ofReal δ • volume
  let : SigmaFinite τ := by
    change SigmaFinite (ENNReal.ofReal δ • (volume : Measure Space))
    change SigmaFinite (δ.toNNReal • (volume : Measure Space))
    infer_instance
  have b := Measure.rnDeriv_le_of_le_smul (ν := volume) (μ := τ)
    (c := ENNReal.ofReal δ) le_rfl
  filter_upwards [Measure.rnDeriv_le_rnDeriv_of_le (ν := volume) h,
    Measure.rnDeriv_add' σ τ volume,Measure.rnDeriv_lt_top σ volume,b] with x hx ex sx bx
  rw [ex,Pi.add_apply] at hx
  have t : ρ.rnDeriv volume x ≤ σ.rnDeriv volume x + ENNReal.ofReal δ :=
    hx.trans (add_le_add_right bx _)
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨sx.ne,ENNReal.ofReal_ne_top⟩) t
  rw [ENNReal.toReal_add sx.ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal p] at r
  exact sub_le_iff_le_add'.mpr r

/-- The accepted draw compression controls the one-sided change in gain
for finite changes of the incident pair density. -/
theorem Compression.shift (r : Compression out C) (o : Channel out)
    (hm : μ ≤ volume) (hn : ν ≤ volume) {K : ℝ} (p : 0 ≤ K)
    (b : ∀ᵐ z ∂μ.prod ν,
      pairDensity (scaledRate c q) f g z - pairDensity (scaledRate c q) f' g' z ≤ K) :
    gain μ ν (scaledRate c q) out f g ≤
      gain μ ν (scaledRate c q) out f' g' + ENNReal.ofReal (K*C) • volume := by
  rw [gain_active,gain_active μ ν out c q f' g',Emitter.cloud,Emitter.cloud]
  let w (h j : Space → ℝ) (y : Draw) := ENNReal.ofReal (pairDensity (scaledRate c q) h j y.1)
  have t : w f g ≤ᵐ[((μ.prod ν).prod isotropic).restrict (active c)]
      w f' g' + fun _ => ENNReal.ofReal K :=
    ae_restrict_of_ae ((Measure.quasiMeasurePreserving_fst.ae b).mono fun _ h =>
      (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp h)).trans ENNReal.ofReal_add_le)
  refine le_trans (Measure.map_mono (withDensity_mono t) o.continuous.measurable) ?_
  rw [withDensity_add_right _ measurable_const,withDensity_const,
    Measure.map_add _ _ o.continuous.measurable,
    Measure.map_smul _ o.continuous.measurable.aemeasurable,
    ENNReal.ofReal_mul p,← smul_smul]
  exact add_le_add le_rfl (_root_.smul_le_smul_left _ (r hm hn c))

/-- The essential supremum distance for the two gains is controlled by
that of the two incident pair event weights. -/
theorem Compression.sup_difference (r : Compression out C) (o : Channel out)
    (hm : μ ≤ volume) (hn : ν ≤ volume) (s : 0 ≤ C)
    (hc : c ∈ Icc (52000:ℝ) 52002)
    (i : Integrable f μ) (j : Integrable g ν)
    (i' : Integrable f' μ) (j' : Integrable g' ν)
    {K : ℝ} (p : 0 ≤ K) (b : ∀ᵐ z ∂μ.prod ν,
      ‖pairDensity (scaledRate c q) f g z - pairDensity (scaledRate c q) f' g' z‖ ≤ K) :
    ∀ᵐ x, ‖birthDensity (gain μ ν (scaledRate c q) out f g) x -
      birthDensity (gain μ ν (scaledRate c q) out f' g') x‖ ≤ K*C := by
  have t := scaledRate_bound hc q
  let := t.gain_finite (out := out) i j
  let := t.gain_finite (out := out) i' j'
  have a := r.shift o hm hn p (b.mono fun _ h => (le_abs_self _).trans h)
  have d := r.shift o hm hn p (b.mono fun _ h =>
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans h))
  filter_upwards [density_shift (mul_nonneg p s) a,
    density_shift (mul_nonneg p s) d] with x hx hy
  rw [Real.norm_eq_abs]
  exact abs_sub_le_iff.mpr ⟨hx,hy⟩

/-- On a phase box the gain is Lipschitz in the two incident essential suprema.
The estimate only needs one bound from each population in the bilinear expansion. -/
theorem Compression.lipschitz_top (r : Compression out C) (o : Channel out)
    (hm : μ ≤ volume) (hn : ν ≤ volume) (s : 0 ≤ C)
    (hc : c ∈ Icc (52000:ℝ) 52002) (q : ℝ)
    (i : Integrable f μ) (j : Integrable g ν)
    (i' : Integrable f' μ) (j' : Integrable g' ν)
    {A B U V : ℝ} (p : 0 ≤ A) (t : 0 ≤ B) (u : 0 ≤ U) (v : 0 ≤ V)
    (a : ∀ᵐ x ∂μ, ‖f' x‖ ≤ A) (b : ∀ᵐ x ∂ν, ‖g x‖ ≤ B)
    (d : ∀ᵐ x ∂μ, ‖f x - f' x‖ ≤ U) (e : ∀ᵐ x ∂ν, ‖g x - g' x‖ ≤ V) :
    ∀ᵐ x, ‖birthDensity (gain μ ν (scaledRate c q) out f g) x -
      birthDensity (gain μ ν (scaledRate c q) out f' g') x‖ ≤
      ‖q‖ * 16.9 * (U*B + A*V) * C := by
  apply r.sup_difference o hm hn s hc i j i' j' (by positivity)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (a.and d),
    Measure.quasiMeasurePreserving_snd.ae (b.and e)] with z hz ht
  rw [pairDensity,pairDensity,← mul_sub,norm_mul]
  refine mul_le_mul ((scaledRate_bound hc q).bound z) ?_ (norm_nonneg _) (by positivity)
  rw [show f z.1 * g z.2 - f' z.1 * g' z.2 =
    (f z.1 - f' z.1)*g z.2 + f' z.1*(g z.2 - g' z.2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hz.2 ht.1 (norm_nonneg _) u)
    (mul_le_mul hz.1 ht.2 (norm_nonneg _) p)

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
