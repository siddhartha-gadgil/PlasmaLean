/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActionField

/-! # Stationarity on the translated observation patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {T R d : ℝ} {a c : Space}
    {W : ℕ → ℝ → MaxwellGroup.State} {U : ℝ → MaxwellGroup.State}
    {Z : ℕ → ℝ}

theorem local_subset {D : Set Space} (sub : D ⊆ ball a R)
    {U V : MaxwellGroup.State} :
    (∫ x in D, ‖U x - V x‖^2) ≤ ‖localization a R (U - V)‖^2 := by
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (U-V))).mp (Lp.memLp (U-V))
  have eq : ∀ᵐ x ∂volume.restrict D, ‖U x - V x‖^2 = ‖(U-V) x‖^2 := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub U V)] with x h
    rw [h]; rfl
  rw [integral_congr_ae eq,local_norm,ballEnergy]
  exact setIntegral_mono_set i.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ h => sub h)

theorem stationary_on (sub : ball c d ⊆ ball a R)
    (lim : TendstoUniformlyOn (fun n t => localization a R (W n t))
      (fun t => localization a R (U t)) atTop (Icc 0 T))
    (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, (∫ x in ball c d, ‖W n t x - W n 0 x‖^2) ≤ Z n)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ⇑(U t) =ᵐ[volume.restrict (ball c d)] ⇑(U 0) := by
  let D := ball c d
  have eq (A B : MaxwellGroup.State) :
      (∫ x in D, ‖A x - B x‖^2) = ‖localization c d (A-B)‖^2 := by
    rw [local_norm,ballEnergy]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub A B)] with x h
    rw [h]; rfl
  have small (s : ℝ) (hs : s ∈ Icc 0 T) : Tendsto (fun n => localization c d (W n s))
      atTop (𝓝 (localization c d (U s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (lim.tendsto_at hs))
    intro n
    rw [← map_sub,← map_sub]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← eq]
    exact local_subset sub
  have b := (((small t ht).sub (small 0 ⟨le_rfl,ht.1.trans ht.2⟩)).norm.pow 2)
  have v := le_of_tendsto_of_tendsto b zero (cost.mono fun n h => by
    simp only [← map_sub]
    rw [← eq]
    exact h t ht)
  have h : localization c d (U t) = localization c d (U 0) :=
    sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (localization c d (U t) - localization c d (U 0))]))
  have hh : localize c d (U t) = localize c d (U 0) := h
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (localized c d (U t)),
    ae_restrict_of_ae (localized c d (U 0))] with x hx j k
  rw [hh,k,indicator_of_mem hx,indicator_of_mem hx] at j
  exact j.symm

open Transport
variable {b : ℕ → Space} {τ : ℕ → ℝ} {p : ∀ n, 0 ≤ τ n} {k : ℕ → MaxwellGroup.Kernel}
    {u : ∀ n, History (τ n)} {z : ℕ → ℕ} {V : MaxwellGroup.State} {j : ℝ → Space → Fiber}

theorem static_response {A : ℝ} (pa : A ≤ T) (resp : Response p k u b z a R T V j)
    (sub : ball c d ⊆ ball a R)
    (zero : Tendsto Z atTop (𝓝 0))
    (cost : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 A,
      stateDistance (b (z n)) c d (k (z n)) (extend (p (z n)) (u (z n)) t)
        (extend (p (z n)) (u (z n)) 0) ≤ Z n)
    {J : ℝ → MaxwellGroup.State}
    (matchJ : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume]
      (ball a (R+1+T+1)).indicator (j t))
    (t : ℝ) (ht : t ∈ Icc 0 A) :
    ⇑(forced V (fun s => -J s) t) =ᵐ[volume.restrict (ball c d)] ⇑V := by
  obtain ⟨I,_,m,W,e,l⟩ := resp
  have w : forced V (fun s => -J s) t = forced V (fun s => -I s) t := by
    unfold forced interaction
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    congr 2
    apply integral_congr_ae
    have b := Measure.restrict_mono (Ioc_subset_Ioc_right (b:=0) (ht.2.trans pa)) (le_refl (volume : Measure ℝ))
    filter_upwards [ae_mono b matchJ,ae_mono b m] with s q r
    rw [show J s = I s from Lp.ext (q.trans r.symm)]
  rw [w]
  have bound : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 A,
      (∫ x in ball c d, ‖W n s x - W n 0 x‖^2) ≤ Z n := by
    filter_upwards [cost] with n h s hs
    refine le_trans (le_of_eq ?_) (h s hs)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (e n s),ae_restrict_of_ae (e n 0)] with x v w
    rw [v,w]
  simpa only [MaxwellGroup.initial] using stationary_on sub (l.mono (Icc_subset_Icc_right pa)) zero bound t ht

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
