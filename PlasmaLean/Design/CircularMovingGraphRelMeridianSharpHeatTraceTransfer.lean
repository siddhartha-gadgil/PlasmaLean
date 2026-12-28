/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceDevices

/-! # Pointwise kinetic traces commute with integration over positive times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Transit.Heat Transit.Heat.Signed
variable {α : Fin 6 → ℝ} {δ : ℝ}

theorem mean_space_time (he : 0 < ε) (pl : 0 < Λ)
    (ht : t ∈ Ioc (0:ℝ) 10) (hu : u ∈ Ioc (0:ℝ) 10) (z b : ℝ) :
    Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t u)).prod (volume.restrict (Ioo (z-b) (z+b)))) :=
  (amperes_space_time r he pl (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hu)).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

theorem mean_exchange (he : 0 < ε) (pl : 0 < Λ)
    (ht : t ∈ Ioc (0:ℝ) 10) (hu : u ∈ Ioc (0:ℝ) 10) (l : t ≤ u) (z b : ℝ) :
    Offset.mean (fun y => ∫ s in t..u, amperes r s y) z b =
      ∫ s in Ioc t u, Offset.mean (amperes r s) z b := by
  simp only [Offset.mean,intervalIntegral.integral_of_le l]
  rw [integral_div,integral_integral_swap (mean_space_time (r:=r) he pl ht hu z b)]

theorem ContinuousSections.local_bound (h : ContinuousSections r)
    (ht : t ∈ Ioc (0:ℝ) 10) (hu : u ∈ Ioc (0:ℝ) 10) (z : ℝ) :
    ∃ K : ℝ, ∀ s ∈ Ioc t u, ∀ b ∈ Ioc (0:ℝ) 1, ‖Offset.mean (amperes r s) z b‖ ≤ K := by
  have m : Icc t u ⊆ Ioc (0:ℝ) 10 :=
    fun _ q => ⟨ht.1.trans_le q.1,q.2.trans hu.2⟩
  have a : Icc t u ×ˢ Icc (z-1) (z+1) ⊆ Ioc (0:ℝ) 10 ×ˢ (univ : Set ℝ) :=
    fun _ q => ⟨m q.1,mem_univ _⟩
  obtain ⟨B,k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (h.joint.mono a)
  refine ⟨B,?_⟩
  intro s hs b hb
  have j := m (Ioc_subset_Icc_self hs)
  let G := fun y => instantCurrent r y s
  have e : Offset.mean (amperes r s) z b = Offset.mean G z b :=
    congrArg (· / (2*b)) (integral_congr_ae (ae_restrict_of_ae ((h.agrees s j).mono fun _ d => d.symm)))
  rw [e,Real.norm_eq_abs,←sub_zero (Offset.mean G _ _)]
  apply Offset.mean_near (h.offset j) hb.1
  intro y hy
  rw [sub_zero,←Real.norm_eq_abs]
  exact k (s,y) ⟨Ioc_subset_Icc_self hs,by
    constructor <;> dsimp <;> linarith [hy.1,hy.2,hb.2]⟩

theorem ContinuousSections.transfer_limit (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ)
    (ht : t ∈ Ioc (0:ℝ) 10) (hu : u ∈ Ioc (0:ℝ) 10) (l : t ≤ u) (z : ℝ) :
    Tendsto (Offset.mean (fun y => ∫ s in t..u, amperes r s y) z) (𝓝[>] 0)
      (𝓝 (∫ s in t..u, instantCurrent r z s)) := by
  obtain ⟨B,k⟩ := h.local_bound ht hu z
  rw [intervalIntegral.integral_of_le l]
  have j : Tendsto (fun b => ∫ s in Ioc t u, Offset.mean (amperes r s) z b)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ s in Ioc t u, instantCurrent r z s)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ => B) _ _ (integrable_const B)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact h.limit s (Ioc_subset_Ioc ht.1.le hu.2 hs) z
    · filter_upwards with b
      exact ((mean_space_time (r:=r) he pl ht hu z b).integral_prod_left.div_const
        (2*b)).aestronglyMeasurable
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact k s hs b hb
  exact j.congr' (Eventually.of_forall fun b => (mean_exchange he pl ht hu l z b).symm)


end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
