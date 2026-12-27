/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDrivenUniform

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

variable {T M : ℝ} {E : ℕ → ℝ → Space → ℝ} {W : ℕ → Space × ℝ → ℝ}

/-- Compact radial and momentum cuts are absorbed in D and the
arbitrarily small remainder ε before applying the lateral estimate. -/
def Split (T M : ℝ) (W : ℕ → Space × ℝ → ℝ) (E : ℕ → ℝ → Space → ℝ) :=
  ∀ R ε γ : ℝ, 0 < ε → 0 < γ → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ j in atTop, ∀ᵐ t ∂times T, ∀ᵐ x, ‖x‖ ≤ R →
      ∃ g : ℝ → ℝ → ℝ, (∀ s u, 0 ≤ g s u) ∧ (∀ s u, g s u ≤ M) ∧
        (∀ s ∈ Ioo 0 t, ∀ u ∈ stripe (t-s) (x 2), γ ≤ s →
          γ ≤ |u-s| → γ ≤ |u+s| → g s u ≤ ε) ∧
        E j t x ≤ ε + D*|Lateral.discrepancy (W j) (x,t)| +
          (∫ s in Ioo 0 t, ∫ u in stripe (t-s) (x 2), g s u)

theorem Split.local_error (h : Split T M W E) (pm : 0 ≤ M)
    (moment : ∀ R ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ᵐ q ∂volume.restrict (closedBall (0 : Space) R ×ˢ Icc 0 T),
        |Lateral.discrepancy (W j) q| ≤ ε) :
    Local T E := by
  intro R ε pe
  let f (a : ℝ) := a+a + (2*T*M*a + (2*T*a+4*a*M)*T)
  have cf : Continuous f := by unfold f; fun_prop
  have small : ∀ᶠ a in 𝓝[>] (0:ℝ), f a < ε :=
    (cf.continuousWithinAt).eventually (gt_mem_nhds (by simpa [f] using pe))
  obtain ⟨a,pa,b⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and small).exists
  obtain ⟨D,pd,d⟩ := h R a a pa pa
  filter_upwards [d,moment R _ (div_pos pa pd)] with j hj mj
  change ∀ᵐ q ∂(volume.prod volume).restrict _, _ at mj
  rw [← Measure.prod_restrict] at mj
  have z := Measure.measurePreserving_swap.quasiMeasurePreserving.ae mj
  filter_upwards [hj,ae_restrict_mem measurableSet_Icc,Measure.ae_ae_of_ae_prod z] with t a' ht u
  filter_upwards [a',(ae_restrict_iff' measurableSet_closedBall).mp u] with x hx ux
  intro le
  obtain ⟨g,p,q,w,m⟩ := hx le
  have y : |Lateral.discrepancy (W j) (x,t)| ≤ a/D := ux (by simpa using le)
  refine m.trans ((add_le_add (add_le_add_right ?_ a)
    (front _ pa.le pm pa.le ht.1 ht.2 g p q w)).trans b.le)
  rw [mul_comm]
  exact (le_div_iff₀ pd).mp y

end PlasmaLean.Circular.Construction.Flow.Persist.Driven
