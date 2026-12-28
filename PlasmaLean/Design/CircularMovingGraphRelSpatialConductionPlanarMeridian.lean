/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarInstant

/-! # Nonvanishing of the meridional current for measurable column families -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

variable {F : ℝ → ℝ → ℝ} {φ : ℝ}

theorem readCut_cont (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) (pc : 0 ≤ C)
    (f : CappedCut w x y e M P D Z L C par α φ F) (meas : measurableCut F) :
    ContinuousOn (readCut F) (Ioo 0 10) := by
  have k := regular w x y m hc hq hz cap pos f
  obtain ⟨A,pA,u⟩ := recovered_bound w x y m hc hq hz cap pos pc f
  have j : Integrable (fun _ => A*10^2) angles :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ev : ∀ᶠ x in 𝓝 t, x ∈ Ioo (0:ℝ) 10 := isOpen_Ioo.mem_nhds ht
  apply tendsto_integral_filter_of_dominated_convergence
    (F:=fun h s => recovered (F s) h) (f:=fun s => recovered (F s) t)
    (fun _ => A*10^2) _ _ j
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨g,c,a⟩ := k s (Ioc_subset_Icc_self hs)
    rw [recovered,(read_limit c a ht).limUnder_eq]
    apply (c.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr'
    filter_upwards [ev] with x hx
    exact (read_limit c a hx).limUnder_eq.symm
  · exact ev.mono fun _ hx => recovered_meas meas hx k
  filter_upwards [ev] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs]
  exact (u x hx s (Ioc_subset_Icc_self hs)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2.le 2) pA)

/-- Under joint measurability of the two-column current, the angular
average of that actual current has a nonzero quadratic coefficient.
The conclusion concerns the raw current at almost every sufficiently
early time, independently of which measurable representatives were used. -/
theorem meridional_current (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i) (pc : 0 ≤ C)
    (f : CappedCut w x y e M P D Z L C par α φ F) (meas : measurableCut F) (he : e ≠ 0) :
    ContinuousOn (readCut F) (Ioo 0 10) ∧
    rawCut F =ᵐ[volume.restrict (Ioc (0:ℝ) 10)] readCut F ∧
    Tendsto (fun h => readCut F h / h^2) (𝓝[>] 0) (𝓝 (launchImpulse w x y e 1 φ)) ∧
    Tendsto (fun h => (∫ s in (0:ℝ)..2*π, ∫ t in Ioc 0 h, F s t) / h^3)
      (𝓝[>] 0) (𝓝 (launchImpulse w x y e 1 φ / 3)) ∧
    ∃ δ ∈ Ioc (0:ℝ) 10, ∀ᵐ h ∂volume.restrict (Ioc 0 δ),
      0 < total x e * |Stress.meridional (torusMap w.v.R w.v.z) w.v.G φ| / 8 * h^2 ∧
      total x e * |Stress.meridional (torusMap w.v.R w.v.z) w.v.G φ| / 8 * h^2 < |rawCut F h| := by
  obtain ⟨same,lim⟩ := instantaneous w x y m hc hq hz cap pos pc f meas
  refine ⟨readCut_cont w x y m hc hq hz cap pos pc f meas,same,lim,
    cut_converges w x y m hc hq hz cap pos pc f he ?_,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ)<10))] with h ht
    exact meas.average (show h < 10 from ht).le
  let J := total x e * |Stress.meridional (torusMap w.v.R w.v.z) w.v.G φ| / 8
  obtain ⟨eq,nz⟩ := launch_nonzero w x y he zero_lt_one φ
  have v : |launchImpulse w x y e 1 φ| = 2*J := by rw [eq]; unfold J; ring
  have p : 0 < J := by linarith [abs_pos.mpr nz]
  obtain ⟨δ,pδ,j⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (lim.abs.eventually (lt_mem_nhds (show J < |launchImpulse w x y e 1 φ| by linarith)))
  have h : min δ 10 ∈ Ioc (0:ℝ) 10 := ⟨lt_min pδ (by norm_num),min_le_right _ _⟩
  refine ⟨_,h,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right h.2)) same] with t ht k
  have q : J < |readCut F t / t^2| := j ⟨ht.1,ht.2.trans (min_le_left _ _)⟩
  rw [k]
  refine ⟨mul_pos p (sq_pos_of_pos ht.1),?_⟩
  rwa [abs_div,abs_of_nonneg (sq_nonneg t),lt_div_iff₀ (sq_pos_of_pos ht.1)] at q

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
