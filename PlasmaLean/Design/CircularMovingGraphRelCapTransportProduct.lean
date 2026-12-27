/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransport

/-! # Coupling a strongly convergent force to the weak phase limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace



variable {ψ : Probe} {s : Sensors} {P : Parameters} {L C r : ℝ} {b : Space}
    {U V : Space → Values} {u : Total} {a : Space}

theorem LinearGrowth.dominated (h : LinearGrowth ψ C)
    (m : Measurable U) (i : IntegrableOn U (ball b r))
    (d : ∀ᵐ x ∂volume.restrict (ball b r), StoppedCell P s L (atPoint u (x+a))) :
    IntegrableOn (evalAt ψ u a U) (ball b r) ∧
      ‖∫ x in ball b r, evalAt ψ u a U x‖ ≤
        capacity s L C * (volume.real (ball b r) + ∫ x in ball b r, ‖U x‖) := by
  have c : IntegrableOn (fun _ : Space => (1 : ℝ)) (ball b r) :=
    integrableOn_const measure_ball_lt_top.ne
  have j := (c.add i.norm).const_mul (capacity s L C)
  have g : ∀ᵐ x ∂volume.restrict (ball b r),
      ‖evalAt ψ u a U x‖ ≤ capacity s L C * (1 + ‖U x‖) :=
    d.mono fun x e => h.bound e x (U x)
  refine ⟨j.mono' (h.meas u a m).restrict g,(norm_integral_le_of_norm_le j g).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add c i.norm,setIntegral_const,smul_eq_mul,mul_one]

theorem LinearGrowth.error (h : LinearGrowth ψ C)
    (m : Measurable U) (i : IntegrableOn U (ball b r))
    (n : Measurable V) (j : IntegrableOn V (ball b r))
    (d : ∀ᵐ x ∂volume.restrict (ball b r), StoppedCell P s L (atPoint u (x+a))) :
    dist (∫ x in ball b r, evalAt ψ u a U x) (∫ x in ball b r, evalAt ψ u a V x) ≤
      capacity s L C * ∫ x in ball b r, ‖U x - V x‖ := by
  rw [dist_eq_norm,← integral_sub (h.dominated m i d).1 (h.dominated n j d).1,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((i.sub j).norm.const_mul (capacity s L C))
    (d.mono fun x e => h.stable e x (U x) (V x))

theorem LinearGrowth.product {W : ℕ → Space → Values} {f : ℕ → Total} {c : ℕ → Space}
    {B : ℕ → Space → Cell} {g : Space → Cell}
    (h : LinearGrowth ψ C) (m : Measurable U) (i : IntegrableOn U (ball b r))
    (k : ∀ n, Measurable (W n)) (j : ∀ n, IntegrableOn (W n) (ball b r))
    (l : Tendsto (fun n => ∫ x in ball b r, ‖U x - W n x‖) atTop (𝓝 0))
    (t : ∀ᵐ x ∂volume.restrict (ball b r), CellLimit P s L (fun n => B n x) (g x))
    (e : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (ball b r), B n x = atPoint (f n) (x + c n)) :
    Tendsto (fun n => ∫ x in ball b r, evalAt ψ (f n) (c n) (W n) x) atTop
      (𝓝 (∫ x in ball b r, integralTest (ψ x (U x)) (g x))) := by
  have d : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (ball b r),
      StoppedCell P s L (atPoint (f n) (x + c n)) := by
    filter_upwards [e] with n a
    filter_upwards [t,a] with x g w
    rw [← w]
    exact g.seq n
  have v : Tendsto (fun n => ∫ x in ball b r, evalAt ψ (f n) (c n) U x) atTop
      (𝓝 (∫ x in ball b r, integralTest (ψ x (U x)) (g x))) := by
    have z : IntegrableOn (fun _ : Space => (1 : ℝ)) (ball b r) :=
      integrableOn_const measure_ball_lt_top.ne
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => capacity s L C * (1 + ‖U x‖))
      (.of_forall fun n => (h.meas (f n) (c n) m).restrict) ?_
      ((z.add i.norm).const_mul (capacity s L C)) ?_
    · filter_upwards [d] with n a
      exact a.mono fun x q => h.bound q x (U x)
    obtain ⟨N,w⟩ := eventually_atTop.1 e
    filter_upwards [t,ae_all_iff.mpr fun n => ae_all_iff.mpr (w n)] with x v p
    refine (show Tendsto _ _ _ from v.whole (h.slot x (U x))).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n l
    exact congrArg (integralTest _) (p n l)
  refine v.congr_dist ?_
  have q := l.const_mul (capacity s L C)
  rw [mul_zero] at q
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (d.mono fun n g => h.error m i (k n) (j n) g) q

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
