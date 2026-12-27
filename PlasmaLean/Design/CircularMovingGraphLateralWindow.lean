/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLateral

/-! # Lateral flux on a backward light cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Lateral
open Metric Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

/-- Quantitative smallness can be achieved by successive choices of
inner radius, smoothing scale and approximation index. The choices and
the auxiliary law may vary with the vertex center. -/
def Window (T v R ε : ℝ) (W : Space × ℝ → ℝ) (x : Space) : Prop :=
  ∃ (U : Space × ℝ → ℝ) (F : Space × ℝ → Space) (A : Space → ℝ)
    (G : Space × ℝ → ℝ) (g : ℝ × ℝ → ℝ) (δ : ℝ),
    Inputs x T v U F A G ∧ 0 ≤ δ ∧ |x 2|+T ≤ R ∧
    IntegrableOn g (Icc 0 T ×ˢ Icc (-R) R) ∧
    (∀ t ∈ Icc 0 T, Integrable (plane g x t)) ∧
    (∀ᵐ q ∂cylinder x T, W q ≤ U q + g (q.2,q.1 2) + δ) ∧
    budget x T A G / (1-v) + 2*π*T*(∫ q in Icc 0 T ×ˢ Icc (-R) R, |g q|) +
      volume.real (ball x T)*δ ≤ ε

def discrepancy (W : Space × ℝ → ℝ) (p : Space × ℝ) :=
  ∫ y in ball p.1 p.2, W (y,p.2-‖y-p.1‖)

theorem discrepancy_meas {W : Space × ℝ → ℝ} (m : Measurable W) :
    Measurable (discrepancy W) := by
  let S := {q : (Space × ℝ) × Space | dist q.2 q.1.1 < q.1.2}
  have ms : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_fst.snd
  let f (q : (Space × ℝ) × Space) := W (q.2,q.1.2-‖q.2-q.1.1‖)
  have mf : Measurable f :=
    m.comp (show Measurable (fun q : (Space × ℝ) × Space => (q.2,q.1.2-‖q.2-q.1.1‖)) by fun_prop)
  have e : discrepancy W = fun p => ∫ y, S.indicator f (p,y) := by
    funext p
    unfold discrepancy
    rw [← integral_indicator measurableSet_ball]
    rfl
  rw [e]
  exact (mf.indicator ms).stronglyMeasurable.integral_prod_right'.measurable

/-- (M27), in the epsilon characterization of convergence of the essential
supremum on K × [0,T]. The exceptional set may depend on the index. -/
theorem uniform {K : Set Space} {T v R : ℝ} {W : ℕ → Space × ℝ → ℝ}
    (mk : MeasurableSet K) (hv : v < 1) (m : ∀ j, Measurable (W j)) (p : ∀ j q, 0 ≤ W j q)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ K, Window T v R ε (W j) x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ q ∂volume.restrict (K ×ˢ Icc 0 T), |discrepancy (W j) q| ≤ ε := by
  intro ε pe
  filter_upwards [small ε pe] with j hj
  have h : ∀ᵐ x ∂volume.restrict K, ∀ᵐ t ∂volume.restrict (Icc 0 T),
      |discrepancy (W j) (x,t)| ≤ ε := by
    filter_upwards [ae_restrict_mem mk] with x hx
    obtain ⟨U,F,A,G,g,δ,r,pd,hz,i,b,c,l⟩ := hj x hx
    filter_upwards [r.full hv pd hz (p j) i b c] with t ht
    have a : 0 ≤ discrepancy (W j) (x,t) := integral_nonneg fun _ => p j _
    rw [abs_of_nonneg a]
    exact ht.trans l
  change ∀ᵐ q ∂(volume.prod volume).restrict (K ×ˢ Icc 0 T), _
  rw [← Measure.prod_restrict,Measure.ae_prod_iff_ae_ae
    (measurableSet_le (show Measurable (fun q => |discrepancy (W j) q|) from
      continuous_abs.measurable.comp (discrepancy_meas (m j))) measurable_const)]
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.Lateral
