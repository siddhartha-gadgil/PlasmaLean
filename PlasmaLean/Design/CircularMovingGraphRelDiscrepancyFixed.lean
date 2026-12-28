/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySplit

/-! # Convergence at fixed comparison scale on shorter physical prefixes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

variable {A L R ρ C : ℝ} {D : Set Space} {φ χ : Weight}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Fin 6 → Spacetime → Space → ℝ} {U : Spacetime → Values}

variable {δ : ℕ → ℝ} {V : ℕ → Spacetime → Values}

variable {S H : Fin 6 → Spacetime → Space → ℝ}

theorem zone_finite (A R : ℝ) (k : IsCompact D) : IsFiniteMeasure (zone A D R) := by
  let : IsFiniteMeasure (volume.restrict (sectionSet A D)) := section_finite A k
  let : IsFiniteMeasure (volume.restrict (closedBall (0:Space) R)) :=
    ⟨by simp; finiteness⟩
  unfold zone sectionMeasure
  infer_instance

theorem Dynamics.residual_tendsto (w : Dynamics A D R m rate δ V U)
    (q : Fin 6 → ℝ) (b : Local A D R φ)
    (c : ∀ i, ContDiff ℝ 2 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (l : ∀ i, Integrable (Function.uncurry (S i)) (zone A D R)) :
    Tendsto (fun n => residualCost (zone A D R) φ S (forward m q rate (δ n) (V n) χ))
      atTop (𝓝 (residualCost (zone A D R) φ S (generator m q rate U χ))) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨_,p⟩ := b.test_bound i
  exact ((Strong.constant (l i)).sub (w.operators q c s i).1).norm.multiply_left
    (b.test_meas i) (ae_of_all _ p)

theorem Dynamics.profile_tendsto (w : Dynamics A D R m rate δ V U)
    (q : Fin 6 → ℝ) (b : Local A D R φ) (c : Test χ) (h : ∀ i, LimitBox C (H i)) :
    Tendsto (fun n => profileCost (zone A D R) H χ (adjoint m q rate (δ n) (V n) φ))
      atTop (𝓝 (profileCost (zone A D R) H χ (adjointLimit m q rate U φ))) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨B,p⟩ := (c.supp i).exists_bound_of_continuous (c.cont i)
  have t : Measurable (test χ i) := (c.cont i).measurable.comp unpack.measurable
  apply (w.operators q b.smooth b.compact i).2.norm.multiply
    ((h i).1.sub t).norm (B:=C+B)
  filter_upwards with y
  have l := (h i).2 y.1 y.2
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add ((Real.norm_of_nonneg l.1).trans_le l.2)
    (p (unpack y)))

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {T B : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {par : Parameters} {g : Fin 6 → Spacetime → Space → ℝ}
    {P : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ}

theorem Dynamics.form_tendsto (w : Dynamics A D R m rate δ V U)
    (q : Fin 6 → ℝ) (b : Local A D R φ)
    (cap : L ≤ R) (h : ∀ i, LimitBox B (H i))
    (r : Sample τ f T L C a s par P z g) (hi : StrictMono ι)
    (l : ∀ i, Weak (phase T L)
      (fun n y => |aligned τ P a z i (ι n) y.1 y.2 - H i y.1 y.2|) (M i))
    (t : A < T) :
    Tendsto (fun n => form (zone A D L) (adjoint m q rate (δ n) (V n) φ)
      (difference (fun i => centered P a z i (ι n)) H))
      atTop (𝓝 (form (zone A D L) (adjointLimit m q rate U φ) M)) := by
  have d : Singular L rate := by
    intro i
    obtain ⟨N,p,r⟩ := w.singular i
    exact ⟨N,p,fun v hv => r v (ball_subset_ball (by linarith : L+1 ≤ R+1) hv)⟩
  obtain ⟨K,k,j⟩ := section_box A w.compact
  apply tendsto_finsetSum
  intro i _
  exact Weak.centered_action r hi (h i) (l i) (section_meas A w.compact.measurableSet)
    j k (fun _ hx => hx.1) t w.mass q b.smooth b.compact d w.meas w.positive
    w.small w.finite w.target w.conv

theorem centered_meas (r : Sample τ f T L C a s par P z g) (n : ℕ) (i : Fin 6) :
    Measurable (Function.uncurry (centered P a z i n)) := by
  have l : Continuous (move (a (z n))) := continuous_id.add continuous_const
  exact (r.meas i (z n)).comp ((l.measurable.comp measurable_fst).prodMk measurable_snd)

theorem centered_range (r : Sample τ f T L C a s par P z g) {n : ℕ} (u : A ≤ τ (z n))
    (p : A ≤ T) {d : Calibrated}
    (law : Law A L s par d (fun i => centered P a z i n) Q)
    (h : ∀ i, LimitBox B (H i)) (i : Fin 6) :
    ∀ᵐ y ∂zone A D R, ‖centered P a z i n y.1 y.2 - H i y.1 y.2‖ ≤ s.v.M+B := by
  have q := centered_slot r p u
  have v : ∀ᵐ y ∂zone A D R, centered P a z i n y.1 y.2 ∈ Icc 0 s.v.M := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage (centered_meas r n i))).mpr
    filter_upwards [cylinder_ae q le_rfl,cylinder_ae law.stop le_rfl] with x hx b
    apply ae_restrict_of_ae
    filter_upwards [hx i,species_ae b.box i] with t e m
    rwa [Function.uncurry,e]
  filter_upwards [v] with y e
  have d := (h i).2 y.1 y.2
  exact (norm_sub_le _ _).trans (add_le_add ((Real.norm_of_nonneg e.1).trans_le e.2)
    ((Real.norm_of_nonneg d.1).trans_le d.2))

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
