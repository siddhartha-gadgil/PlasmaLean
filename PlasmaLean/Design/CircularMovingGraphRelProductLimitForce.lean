/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitDominated

/-! # Integrability and current independence of the streamed term -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

open Transport

/-- Two representatives of the current on the same enlarged ball give
the same retarded field up to the chosen terminal time. -/
theorem same_current {A : ℝ} {J K : ℝ → MaxwellGroup.State}
    (V : MaxwellGroup.State) (h : J =ᵐ[volume.restrict (Ioc 0 A)] K)
    {t : ℝ} (e : t ∈ Icc 0 A) :
    forced V (fun s => -J s) t = forced V (fun s => -K s) t := by
  unfold forced interaction
  rw [intervalIntegral.integral_of_le e.1,intervalIntegral.integral_of_le e.1]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right e.2) le_rfl) h]
    with s i
  rw [i]

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {b : Calibrated} {q : Fin 6 → ℝ} {M N Q : ℕ → ℝ}
    {src : ∀ n, Source q (T n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta b) (s.gain b P))}
    {φ : Weight} {A : ℝ} {m : Fin 6 → ℝ} {R δ : ℕ → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ∀ n, History (T n)}

variable (r : ∀ n, Mild.Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))

variable (w : Sample T f S L C c s P F z g)
    {center : Space} {radius : ℝ}
    {V : MaxwellGroup.State} {H : Space → Space}
    (a : A ∈ Ioo 0 S)
    (inc : Transport.Background (D ∘ z) (c ∘ z) center radius A H)
    (response : Response p k u c z center radius A V (sourceMoment m q L g))

include r w a inc response

/-- Time measurability of the streamed term follows from the moment
convergence on almost every slice. This avoids choosing a jointly
measurable representative of an L²-valued Maxwell curve. -/
theorem stream_integrable (h : Test φ) (d : ∀ i, ContDiff ℝ 1 (φ i))
    (y : Windowed φ center radius) {J : ℝ → MaxwellGroup.State}
    (j : IntegrableOn J (Ioc 0 A))
    (eq : ∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
      (ball center (radius+1+A+1)).indicator (sourceMoment m q L g t)) :
    IntervalIntegrable (Transport.tested center radius L g (Transport.streaming m q φ)
      (forced V (fun t => -J t)) H) volume 0 A := by
  obtain ⟨K,_,e,W,bw,con⟩ := response
  obtain ⟨C₀,bd⟩ := streaming_growth pm q d h.supp
  apply w.stream_dominated a bd inc.meas inc.localInt j
  have e₁ : J =ᵐ[volume.restrict (Ioc 0 A)] K := by
    filter_upwards [eq,e] with t u v
    exact Lp.ext (u.trans v.symm)
  have e₂ : ∀ᶠ n in atTop, A < T (z n) := by
    obtain ⟨l,v,u⟩ := exists_between a.2
    exact (w.mono.tendsto_atTop.eventually (w.reach l u)).mono fun _ q => v.trans_le q
  let Y := fun n t => moment (stream m q (E (k (z n)) (p (z n)) (u (z n)))
    (B (k (z n)) (p (z n)) (D (z n)) (u (z n))) (offsetTest (c (z n)) φ)) t (f (z n) t)
  have cy (n) : Continuous (Y n) :=
    (stream_test m q _ _ (offset_smooth (c (z n)) d)
      (offset_test (c (z n)) h).supp pm).continuous_moment (r (z n)).evolution.equation.cont
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (cy n).aestronglyMeasurable)
  filter_upwards [slices w a.2 center radius,ae_restrict_mem measurableSet_Ioc] with t l ht
  have v := Ioc_subset_Icc_self ht
  let U := forced V (fun t => -K t)
  have j := (bd t).product (B := fun n => lab T L F c z n t) (g := stateAt L g t)
    (f := fun n => f (z n) t) (c := c ∘ z)
    (pair_meas (U t) inc.meas) (pair_int (U t) inc.localInt)
    (fun n => pair_meas (W n t) (incident_cont (D ∘ z) (c ∘ z) n t).measurable)
    (fun n => pair_int (W n t) (incident_int (D ∘ z) (c ∘ z) center radius n t))
    (inc.pair_limit con v) l.1 (e₂.mono fun n q => l.2 n q)
  unfold Transport.tested
  rw [same_current V e₁ v]
  apply j.congr'
  filter_upwards with n
  exact (Transport.pairing pm q d h.supp y t (f (z n) t) (bw n t) (D (z n))).symm

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
