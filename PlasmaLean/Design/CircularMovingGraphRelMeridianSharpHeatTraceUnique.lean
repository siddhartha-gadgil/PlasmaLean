/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceWeak

/-! # Identification with the physical weak density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


variable {F g G : ℝ → ℝ}

theorem uniform_pair (j : Integrable F) (c : Continuous g) (k : HasCompactSupport g)
    (u : TendstoUniformlyOn (blur F) G (𝓝[>] 0) univ) (l : Continuous G) :
    Tendsto (fun b => ∫ z, g z * blur F b z) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, g z * G z)) := by
  have int := c.integrable_of_hasCompactSupport (μ:=volume) k
  have m : Integrable (fun z => g z * G z) :=
    (c.mul l).integrable_of_hasCompactSupport k.mul_right
  have pos : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖g z‖ + ‖g z * G z‖) _ _ (int.norm.add m.norm)
  · filter_upwards with z
    exact (u.tendsto_at (mem_univ z)).const_mul (g z)
  · exact pos.mono (fun _ pb => (blur_meas j int pb).aestronglyMeasurable)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u 1 zero_lt_one] with b h
  filter_upwards with z
  have a := h z (mem_univ _)
  rw [dist_comm,dist_eq_norm] at a
  have q : ‖g z * blur F b z - g z * G z‖ ≤ ‖g z‖ := by
    rw [←mul_sub,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) a.le
  exact (norm_le_norm_sub_add _ _).trans (add_le_add q le_rfl)

/-- A continuous limit of the unnormalized Gaussian readings is the weak
density, with exactly the same normalization as a constant detector. -/
theorem uniform_ae (j : Integrable F)
    (u : TendstoUniformlyOn (blur F) G (𝓝[>] 0) univ) (l : Continuous G) :
    ∀ᵐ z, G z / normalization = F z := by
  have k : ∀ᵐ z, G z = normalization * F z := by
    apply ae_eq_of_integral_contDiff_smul_eq l.locallyIntegrable
      (j.const_mul normalization).locallyIntegrable
    intro g c h
    exact tendsto_nhds_unique (uniform_pair j c.continuous h u l)
      (blur_weak j c.continuous h)
  filter_upwards [k] with z hz
  rw [hz,mul_div_cancel_left₀ _ normalization_pos.ne']

theorem rescale {A : ℝ → ℝ → ℝ} {K : ℝ} (pK : 0 < K)
    (u : Approximable (window r) (fun b y => blur (A y.1) (K*b) (K*y.2))) :
    Approximable (window r) (fun b y => blur (A y.1) b y.2) := by
  intro e pe
  obtain ⟨g,h,j⟩ := u _ pe
  have m : Tendsto (fun b : ℝ => b/K) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have c : Continuous (fun b : ℝ => b/K) := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with b pb
    exact div_pos pb pK
  refine ⟨fun y => g (y.1,y.2/K),h.comp (by fun_prop) (fun _ hy => ⟨hy.1,mem_univ _⟩),?_⟩
  filter_upwards [m.eventually j] with b hb y hy
  simpa only [mul_div_cancel₀ _ pK.ne'] using hb (y.1,y.2/K) ⟨hy.1,mem_univ _⟩


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
