/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontBound

/-! # Quadratic mass bound for the two-sided strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

variable {δ k σ η T R U ε B A M : ℝ} {ρ : Space → ℝ}
    {G : Phase → Space} {D : Phase → ℝ} {i : Fin 6}

/-- Uniform cost of the initial and integrated residual pairings. -/
theorem Kato.test (law : Kato T R A M i G D) (pt : 0 ≤ T) (a : 0 ≤ A) (m : 0 ≤ M)
    (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (w : Weight R ε U ρ) :
    Integrable (integrand i G D (probe k σ η) ρ) (region T R) ∧
      (∫ y, integrand i G D (probe k σ η) ρ y ∂region T R) ≤
        (A + M*T) * cost k * U * η := by
  obtain ⟨ig,b⟩ := law _ (probe_smooth k σ η) (probe_pos k σ η)
    ⟨_,window pk s p T⟩ ρ w.smooth w.pos w.radial
  have n := cost_pos pk
  refine ⟨ig,b.trans ?_⟩
  exact (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left (slice pk s p 0) a)
    (mul_le_mul_of_nonneg_left (spacetime pk s p pt) m)) w.mass
    (integral_nonneg w.pos) (by positivity)).trans_eq (by ring)

def constant (T A M U k δ : ℝ) := 2 * ((A + M*T) * cost k * U) / (δ * exp (-k))

theorem Kato.estimate (law : Kato T R A M i G D) (pt : 0 ≤ T) (a : 0 ≤ A) (m : 0 ≤ M)
    (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (d : 0 < δ)
    (e : 0 < ε) (w : Weight R ε U ρ)
    (small : 1+2*B/ε ≤ δ/(2*η)) (v : ∀ p ∈ ball (0:Space) R, |velocity i p| ≤ 1-δ)
    (md : AEStronglyMeasurable D (region T R))
    (b : ∀ᵐ y ∂region T R, ‖G y‖ ≤ B) (n : ∀ᵐ y ∂region T R, 0 ≤ D y)
    (off : ∀ᵐ y ∂region T R, -(k+1)*η ≤ y.1.1-σ*y.1.2 → y.1.1-σ*y.1.2 < 0 → D y = 0) :
    Integrable (band k σ η ρ D) (region T R) ∧
      (∫ y, band k σ η ρ D y ∂region T R) ≤ constant T A M U k δ * η^2 := by
  obtain ⟨ig,c⟩ := law.test pt a m pk s p w
  let K := δ/(2*η)*exp (-k)
  have kp : 0 < K := by unfold K; positivity
  have ha : ∀ᵐ y ∂region T R,
      K * ‖band k σ η ρ D y‖ ≤ integrand i G D (probe k σ η) ρ y := by
    have rb : ∀ᵐ y ∂region T R, y.2 ∈ ball (0:Space) R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)
    filter_upwards [rb,b,n,off] with y hy hb hn ho
    have t : 0 ≤ band k σ η ρ D y := by
      unfold band
      split
      · exact mul_nonneg (mul_nonneg (beta_pos _).le (w.pos _)) hn
      exact le_rfl
    rw [Real.norm_of_nonneg t]
    exact front_bound pk s p d e w small (v _ hy) hb hn ho
  have mb : AEStronglyMeasurable (band k σ η ρ D) (region T R) := by
    have j : Measurable (fun y : Phase => beta y.1.2 * ρ y.2) :=
      (beta_smooth.continuous.measurable.comp (measurable_snd.comp measurable_fst)).mul
        (w.smooth.continuous.measurable.comp measurable_snd)
    exact (j.aestronglyMeasurable.mul md).indicator
      (measurableSet_le (show Measurable (fun y : Phase => |y.1.1-σ*y.1.2|) by fun_prop)
        measurable_const)
  have ib : Integrable (band k σ η ρ D) (region T R) := by
    apply (ig.div_const K).mono' mb
    filter_upwards [ha] with y hy
    rw [le_div_iff₀ kp,mul_comm]
    exact hy
  refine ⟨ib,?_⟩
  have q := (integral_mono_ae (ib.const_mul K) ig
    (ha.mono (fun y hy => (mul_le_mul_of_nonneg_left (le_abs_self _) kp.le).trans
      (by rwa [Real.norm_eq_abs] at hy)))).trans c
  rw [integral_const_mul] at q
  apply le_of_mul_le_mul_left _ kp
  refine q.trans_eq ?_
  unfold K constant
  field_simp

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
