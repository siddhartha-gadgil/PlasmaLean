/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyMaxwell

/-! # Field history on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P' : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {τ ρ M N P R δ : ℕ → ℝ} {G : ℕ → ℝ → Cell → Cell}
    {src : ∀ n, Source q (τ n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total}
    {T : ℝ} {b₀ : Space} {h : ℕ → ℝ} {V : MaxwellGroup.State}


namespace Sample

variable {R₀ : ℝ}
    (w : Sample τ f T L C (fun _ => 0) s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) R₀ (x n) (Y n) (u n) (f n))

include w r
theorem global_fields {J : ℝ → MaxwellGroup.State} {B : ℝ}
    (i : Integrable J)
    (val : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t)
    (cap : ∀ n, M n + τ n*N n ≤ B)
    (unit : ∀ n, (k n).UnitAt (h n)) (thin : Tendsto h atTop (𝓝 0))
    (init : Tendsto Y atTop (𝓝 V)) {d : ℝ} (pd : d ∈ Ico 0 T) :
    TendstoUniformlyOn (fun n => extend (p (z n)) (u (z n)))
      (forced V (fun t => -J t)) atTop (Icc 0 d) := by
  let W (n : ℕ) := emission m q pm (τ n) (r n).evolution.equation.cont
  let A (n : ℕ) (t : ℝ) := W (z n) (projIcc 0 (τ (z n)) (p (z n)) t)
  let G (n : ℕ) := extend (p (z n)) ((k (z n)).drive (W (z n)))
  have reach := w.mono.tendsto_atTop.eventually (w.reach d pd.2)
  have eq (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (τ (z n))) :
      A n t = current m q pm (f (z n) t) := by
    unfold A
    rw [projIcc_of_mem _ ht]
    rfl
  have a : Tendsto (fun n => ∫ t in Ioc 0 d, ‖(k (z n)).source (A n t) - J t‖) atTop (𝓝 0) := by
    refine source_converges (R := R₀ + T + 1) (C := CapLocal.ceiling q B L)
      (fun n => unit (z n)) (thin.comp w.mono.tendsto_atTop)
      (fun n => ((W (z n)).continuous.comp continuous_projIcc).aestronglyMeasurable) ?_ ?_ ?_
    · intro n
      filter_upwards with t
      let j := z n
      let a := projIcc 0 (τ j) (p j) t
      have l := (add_le_add_right (mul_le_mul_of_nonneg_right a.property.2
        (src j).safe.growth) (M j)).trans (cap j)
      exact (CapLocal.bounded_moments m q pm
        (((r j).evolution.box a.val a.property).mono l) (w.cap j a.val a.property)).mono
        (fun _ q _ => q.2)
    · filter_upwards [reach] with n v
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t l
      have e : t ∈ Icc 0 (τ (z n)) := ⟨l.1.le,l.2.trans v⟩
      rw [eq n t e]
      filter_upwards [current_support m q pm _ ((r (z n)).location t e).1] with y j o
      exact j (fun a => o (closedBall_subset_ball
        (show R₀+t < R₀+T+1 by linarith [l.2,pd.2]) a))
    · have sm := Measure.restrict_mono (show Ioc 0 d ⊆ Ioc 0 T from Ioc_subset_Ioc_right pd.2.le)
        (le_refl (volume : Measure ℝ))
      filter_upwards [ae_mono sm val,ae_mono sm (w.moments m q pm),
        ae_restrict_mem measurableSet_Ioc] with t e a ht
      filter_upwards [e,a] with y b c
      rw [b]
      refine c.congr' ?_
      filter_upwards [reach] with n l
      rw [zero_add,eq n t ⟨ht.1.le,ht.2.trans l⟩]
  have l : Tendsto (fun n => ∫ t in Ioc 0 d, ‖G n t - -J t‖) atTop (𝓝 0) := by
    change Tendsto (fun n => ∫ t in Ioc 0 d, ‖-(k (z n)).source (A n t) - -J t‖) _ _
    simpa only [neg_sub_neg, norm_sub_rev (J _)] using a
  have c n : Continuous (G n) := extend_cont _ _
  have y := forced_uniform (fun n => (c n).intervalIntegrable _ _)
    (i.neg.intervalIntegrable) (init.comp w.mono.tendsto_atTop) l
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε pe
  filter_upwards [reach,Metric.tendstoUniformlyOn_iff.mp y ε pe] with n j a t ht
  have b : t ∈ Icc 0 (τ (z n)) := ⟨ht.1,ht.2.trans j⟩
  rw [MaxwellGroup.extend,projIcc_of_mem _ b,(r (z n)).evolution.field.equation]
  exact a t ht

end Sample
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
