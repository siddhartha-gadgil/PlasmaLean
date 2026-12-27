/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitKineticLocal

/-! # Local absolute integrability of the limiting streamed tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {φ : Weight} {A : ℝ}

open Transport

variable {center : Space} {radius : ℝ}

/-- The spatial integral defining a measured phase observation is an
absolutely convergent integral at almost every time. The velocity integral
inside it also converges absolutely at almost every position. -/
theorem phase_dominated (w : Sample T f S L C c s P F z g) (ha : A < S)
    {ψ : ℝ → Transport.Probe} {B : ℝ} (h : ∀ t, LinearGrowth (ψ t) B)
    (U : ℝ → MaxwellGroup.State) {H : Space → Space}
    (m : Measurable H) (i : IntegrableOn H (ball center radius)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 A),
      (∀ᵐ x ∂volume.restrict (ball center radius), Integrable
        (fun y => stateAt L g t x y * ψ t x (pair (U t) H x) y) Species.μ) ∧
      IntegrableOn (fun x => integralTest (ψ t x (pair (U t) H x)) (stateAt L g t x))
        (ball center radius) ∧
      ‖Transport.tested center radius L g ψ U H t‖ ≤
        capacity s L B * (volume.real (ball center radius) +
          ∫ x in ball center radius, ‖pair (U t) H x‖) := by
  have e : ∀ᶠ n in atTop, A < T (z n) := by
    obtain ⟨r,a,b⟩ := exists_between ha
    exact (w.mono.tendsto_atTop.eventually (w.reach r b)).mono fun _ l => a.trans_le l
  obtain ⟨N,b⟩ := eventually_atTop.mp e
  filter_upwards [slices w ha center radius] with t a
  let W := pair (U t) H
  let Q := fun x => integralTest (ψ t x (W x)) (stateAt L g t x)
  have j : AEStronglyMeasurable Q (volume.restrict (ball center radius)) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((h t).meas (f (z n) t) (c (z n)) (pair_meas (U t) m)).restrict)
    filter_upwards [a.1,ae_all_iff.mpr fun n => ae_all_iff.mpr (fun l => a.2 n (b n l))]
      with x d f
    refine (show Tendsto _ _ _ from d.whole ((h t).slot x (W x))).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n l
    exact congrArg (integralTest _) (f n l)
  have y : IntegrableOn (fun _ : Space => (1:ℝ)) (ball center radius) :=
    integrableOn_const measure_ball_lt_top.ne
  have k := pair_int (U t) i
  have ub := (y.add k.norm).const_mul (capacity s L B)
  have d : ∀ᵐ x ∂volume.restrict (ball center radius), ‖Q x‖ ≤ capacity s L B * (1 + ‖W x‖) :=
    a.1.mono fun x e => (h t).bound e.limit x (W x)
  refine ⟨a.1.mono (fun x e => e.limit.integrable ((h t).slot x (W x))),
    ub.mono' j d,(norm_integral_le_of_norm_le ub d).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add y k.norm,setIntegral_const,smul_eq_mul,mul_one]

/-- Force tests are time integrable once measurability is known. The
estimate uses only the local incident field and the uniform energy
bound on the response. -/
theorem stream_dominated (w : Sample T f S L C c s P F z g) (ha : A ∈ Ioo 0 S)
    {ψ : ℝ → Transport.Probe} {B : ℝ} (h : ∀ t, LinearGrowth (ψ t) B)
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State} {H : Space → Space}
    (m : Measurable H) (i : IntegrableOn H (ball center radius)) (j : IntegrableOn J (Ioc 0 A))
    (d : AEStronglyMeasurable
      (Transport.tested center radius L g ψ (forced V (fun t => -J t)) H)
        (volume.restrict (Ioc 0 A))) :
    IntervalIntegrable (Transport.tested center radius L g ψ (forced V (fun t => -J t)) H)
      volume 0 A := by
  let U := forced V (fun t => -J t)
  let K := ‖V‖ + ∫ t in Ioc 0 A, ‖J t‖
  let C := Real.sqrt (volume.real (ball center radius)) * K +
    ∫ x in ball center radius, ‖H x‖
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.le).mpr
  have y : IntegrableOn (fun _ : ℝ => capacity s L B *
      (volume.real (ball center radius) + C)) (Ioc 0 A) :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply y.mono' d
  filter_upwards [w.phase_dominated ha.2 h U m i,ae_restrict_mem measurableSet_Ioc] with t e ht
  refine e.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (capacity_nonneg s L (h t).nonneg))
  exact (pair_bound (U t) i).trans (add_le_add (mul_le_mul_of_nonneg_left
    ((localization_bound center radius (U t)).trans (Transport.response_bound V j (Ioc_subset_Icc_self ht)))
      (Real.sqrt_nonneg _)) le_rfl)

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
