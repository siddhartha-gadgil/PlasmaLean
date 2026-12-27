/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainGradient

/-! # Moving physical daughter gains under both fuel perturbations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {out : Outcome} (a : ProductChart out) (o : Channel out)
    (P : Parameters) {η C B : ℝ} {f g f' g' : Space → ℝ}

theorem source_int (d : Fuel C B f) (t : Fuel C B g) :
    Integrable (a.source P.c P.q f g) := by
  have h := scaledRate_bound P.hc P.q
  exact a.marginal_integrable
    (h.meas.mul ((d.meas.comp measurable_fst).mul (t.meas.comp measurable_snd)))
    (h.integrable d.finite t.finite)

include o in
theorem source_lip (d : Fuel C B f) (t : Fuel C B g) (d' : Fuel C B f') (t' : Fuel C B g') :
    normOne volume (a.source P.c P.q f g - a.source P.c P.q f' g') ≤
      P.K * B * (normOne volume (f-f') + normOne volume (g-g')) := by
  have i := a.source_eq o P.hc P.hq d.toPopulation t.toPopulation
  have j := a.source_eq o P.hc P.hq d'.toPopulation t'.toPopulation
  have b := o.lipschitz_one le_rfl le_rfl P.hc P.hq d.toPopulation t.toPopulation
    d'.toPopulation t'.toPopulation
  unfold normOne
  rw [integral_congr_ae (show (fun x => ‖(a.source P.c P.q f g - a.source P.c P.q f' g') x‖)
      =ᵐ[volume] _ from (i.sub j).mono fun _ e => congrArg norm e)]
  apply b.trans
  have u : 0 ≤ normOne volume (f-f') := integral_nonneg fun _ => norm_nonneg _
  have v : 0 ≤ normOne volume (g-g') := integral_nonneg fun _ => norm_nonneg _
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.mass u) P.nonneg.1)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d'.mass v) P.nonneg.1)).trans_eq ?_
  unfold normOne
  ring

include o in
/-- A translation of the boosted product costs the scale and the two
incident smoothing errors. The acceptance window never moves. -/
theorem source_shift (c : 0 ≤ C) (b : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η : ℝ} {f g : Space → ℝ}, Fuel C B f → Fuel C B g →
      0 < η → ∀ s : Space, ‖s‖ ≤ η →
      (∫ x, ‖a.source P.c P.q f g (x+s) - a.source P.c P.q f g x‖) ≤
        K * (η + error η f + error η g) := by
  obtain ⟨D,u,m⟩ := a.source_gradient P.c P.q c
  have k := P.nonneg.1
  refine ⟨2 * (P.K * B) + D,by positivity,?_⟩
  intro η f g d t p s hs
  have e := d.error_bound p
  have l := t.error_bound p
  let F := smear η f
  let G := smear η g
  obtain ⟨i,j⟩ := m F G (d.smooth p) (t.smooth p)
    (fun _ _ => d.smear_bound p _) (fun _ _ => t.smear_bound p _)
  have r := smooth_shift (a.smooth_source (n:=1) P.c P.q (d.smooth p) (t.smooth p)) i s
  have h := source_lip a o P d t (d.smear_fuel p) (t.smear_fuel p)
  refine (comparison_shift (source_int a P d t)
    (source_int a P (d.smear_fuel p) (t.smear_fuel p)) s).trans ?_
  have z := h.trans (mul_le_mul_of_nonneg_left (add_le_add e.1 l.1) (mul_nonneg k b))
  have v := r.trans (mul_le_mul (le_refl _) hs (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _))
  have w := v.trans (mul_le_mul_of_nonneg_right j p.le)
  refine (add_le_add (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2)) w).trans ?_
  unfold F G
  linear_combination D * e.2 + D * l.2 + 2 * (P.K * B) * p.le

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
