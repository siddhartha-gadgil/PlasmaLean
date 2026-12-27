/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceSeq

/-! # Blow-up at moving points of the corrected interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E) {H : Space → Space}
    {L : ℕ → ℝ} {c : ℕ → Space}

theorem correction_zero (a : Tendsto (fun n => ‖c n‖) atTop atTop) :
    Tendsto (fun n => v.correction.Y (c n)) atTop (𝓝 0) := by
  let O := core v.S v.w
  have cp : IsCompact (closure O) := v.dom.co
  obtain ⟨R,h⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
  let Z := ∫ y in Oᶜ, ‖v.correction.Y y‖^2
  have p : 0 < volume.real (ball (0:Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [Metric.tendsto_nhds]
  intro ε he
  let r := max 1 (Z / (volume.real (ball (0:Space) 1)*ε^2) + 1)
  have pr : 1 ≤ r := le_max_left ..
  have pos : 0 < r := by linarith
  have big : Z < r * volume.real (ball (0:Space) 1)*ε^2 := by
    rw [mul_assoc,← div_lt_iff₀ (by positivity)]
    exact lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
  filter_upwards [a.eventually (eventually_gt_atTop (R+r))] with n hn
  have sub : closedBall (c n) r ⊆ (closure O)ᶜ := by
    intro y hy m
    have q : ‖y‖ ≤ R := h y m
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hy
    linarith [norm_le_norm_sub_add (c n) y]
  have vac : VacuumField (closure O)ᶜ v.correction.Y := v.correction.vacuum
    isClosed_closure.isOpen_compl (fun _ m h => m (subset_closure h))
  have z := (vac.harmonicOnNhd.mono sub).measureReal_ball_mul_norm_sq_le_setIntegral (μ:=volume)
  rw [Measure.addHaar_real_ball volume _ pos.le] at z
  have d : ball (c n) r ⊆ Oᶜ := ball_subset_closedBall.trans (sub.trans (compl_subset_compl.mpr subset_closure))
  have int : IntegrableOn (fun y => ‖v.correction.Y y‖^2) Oᶜ :=
    (memLp_two_iff_integrable_sq_norm v.finite.aestronglyMeasurable).mp v.finite
  have e := z.trans (setIntegral_mono_set int (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ k => d k))
  rw [dist_zero_right]
  by_contra! no
  apply (not_le_of_gt big)
  refine le_trans ?_ e
  have m : r ≤ r ^ Module.finrank ℝ Space := le_self_pow₀ pr (by simp [Space])
  gcongr

theorem escapes (p : Tendsto L atTop atTop)
    (a : Tendsto (fun n => ‖c n‖) atTop atTop) (x : Space) :
    Tendsto (fun n => ‖zoom L c 0 x n‖) atTop atTop := by
  have b := (tendsto_inv_atTop_zero.comp p).smul (tendsto_const_nhds (x:=x))
  rw [zero_smul] at b
  rw [Filter.tendsto_atTop]
  intro R
  filter_upwards [a.eventually (eventually_ge_atTop (R+1)),zoom_eq (c:=c) (d:=0) p x,
    b.norm.eventually (gt_mem_nhds (by simp : ‖(0:Space)‖ < 1))] with n h e g
  simp only [e,Pi.zero_apply,zero_add]
  change ‖(L n)⁻¹ • x‖ < 1 at g
  linarith [norm_sub_le (c n + (L n)⁻¹ • x) ((L n)⁻¹ • x),
    show ‖c n + (L n)⁻¹ • x - (L n)⁻¹ • x‖ = ‖c n‖ by simp]

theorem escaping_sides (p : Tendsto L atTop atTop)
    (a : Tendsto (fun n => ‖c n‖) atTop atTop) :
    SideLimit L c 0 (core v.R v.z) ∅ ∧ SideLimit L c 0 (core v.S v.w) ∅ := by
  have e (x : Space) : ∀ᶠ n in atTop, zoom L c 0 x n ∉ core v.S v.w := by
    obtain ⟨R,h⟩ := v.dom.co.exists_bound_of_continuousOn (continuous_id (X := Space)).continuousOn
    exact ((escapes p a x).eventually (eventually_gt_atTop R)).mono fun n hn m =>
      not_le.mpr hn (h _ (subset_closure m))
  exact ⟨ae_of_all _ fun x => (e x).mono fun n h =>
      iff_of_false (fun j => h (v.dom.nested j)) (notMem_empty _),
    ae_of_all _ fun x => (e x).mono fun n h => iff_of_false h (notMem_empty _)⟩

variable {α : Preparation} {κ : ℝ} {X : Zone α κ 1} {Y : Zone α κ 0.9}
    {e η M P R C : ℝ} {f : ℕ → Total} {U : ℕ → MaxwellGroup.State}

theorem escaping_launch (bd : LaunchCap.Bounds v H C)
    (p : Tendsto L atTop atTop) (a : Tendsto (fun n => ‖c n‖) atTop atTop)
    (init : ∀ n, Initialized v H X Y e η M P R (L n) (f n) (U n))
    (x : Space) (r : ℝ) :
    ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball x r → V y = 0) ∧
      Tendsto (fun n => localization x r (MaxwellGroup.Kernel.moved (-center L c 0 n) (U n)))
        atTop (𝓝 (localization x r V)) := by
  classical
  have eq (n) : ∀ᵐ y, MaxwellGroup.Kernel.moved (-center L c 0 n) (U n) y =
      magnetic ((v.field H-H) (zoom L c 0 y n)) := by
    filter_upwards [MaxwellGroup.Kernel.moved_ae (-center L c 0 n) (U n),
      (measurePreserving_add_left volume (center L c 0 n)).quasiMeasurePreserving.ae
        (init n).2.2.1] with y t j
    rw [t,sub_neg_eq_add,add_comm]
    exact j
  apply state_limit (C:=C) (Y:=fun _ => 0)
  · intro n
    filter_upwards [eq n] with y h
    rw [h]
    exact bd.step _
  obtain ⟨i,o⟩ := escaping_sides v p a
  filter_upwards [i,o,ae_all_iff.mpr eq] with y m k h
  have l := magnetic.continuous.continuousAt.tendsto.comp (correction_zero v (escapes p a y))
  rw [map_zero] at l
  apply l.congr'
  filter_upwards [m,k] with n s t
  simp [h n,TraceVacuum.field,mt s.mp (notMem_empty _),mt t.mp (notMem_empty _)]

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
