/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSelected

/-! # Time-integrated conduction current and its meridional coefficient -/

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

def averaged (f : ℝ → ℝ) (h : ℝ) := (∫ t in Ioc 0 h, f t) / h^3

theorem averaged_limit {f g : ℝ → ℝ} {b : ℝ}
    (c : ContinuousOn g (Icc 0 10)) (same : f =ᵐ[volume.restrict (Ioc 0 10)] g)
    (lim : Tendsto (fun h => g h / h^2) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (averaged f) (𝓝[>] 0) (𝓝 (b/3)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pe
  obtain ⟨δ,pδ,u⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp lim ε pe)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with h ph d q
  change 0 < h at ph
  change h < δ at d
  change h < 10 at q
  have eq := integral_congr_ae
    (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right q.le)) same)
  have k : IntegrableOn g (Ioc 0 h) :=
    (c.integrableOn_compact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right q.le))
  have a (z : ℝ) : IntegrableOn (fun t => z*t^2) (Ioc 0 h) :=
    (Continuous.integrableOn_Icc (by fun_prop : Continuous fun t : ℝ => z*t^2)).mono_set
      Ioc_subset_Icc_self
  have m (z : ℝ) : (∫ t in Ioc 0 h, z*t^2) = z/3 * h^3 := by
    rw [integral_const_mul,← intervalIntegral.integral_of_le ph.le,integral_pow]
    norm_num
    ring
  rw [Real.dist_eq,averaged,eq,div_sub' (pow_pos ph 3).ne',abs_div,
    abs_of_pos (pow_pos ph 3),div_lt_iff₀ (pow_pos ph 3),mul_comm (h^3),
    ← m b,← integral_sub k (a b),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (a ε).integrable ?_).trans_lt
  · rw [m]
    exact mul_lt_mul_of_pos_right (by linarith) (pow_pos ph 3)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have j : dist (g t / t^2) b < ε := u ⟨ht.1,ht.2.trans d.le⟩
  rw [Real.dist_eq,div_sub' (sq_pos_of_pos ht.1).ne',abs_div,abs_of_pos (sq_pos_of_pos ht.1),
    div_lt_iff₀ (sq_pos_of_pos ht.1),mul_comm (t^2)] at j
  rw [Real.norm_eq_abs]
  exact j.le

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {j : CurvedFace} {A B : ℝ → ℝ → ℝ}
    {F : Space → Space} {τ b c : ℝ}

variable (w : Device τ b) (x : Zone w.a c 1) (y : Zone w.a c 0.9)
    {α : Fin 6 → ℝ}

def CurrentCut (e M P D Z L : ℝ) (par : Parameters) (α : Fin 6 → ℝ) (φ : ℝ)
    (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 (2*π), ∃ r : AtPoint w x y e M P D Z L par α (s,φ), F s = transverse w x y r

theorem current_cut_exists (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (ha : M ≤ par.A) (hz : 22 ≤ Z) (pos : ∀ i, 0 ≤ α i) (e φ : ℝ) :
    ∃ D : ℝ, ∀ L, referenceCap e M P D 10 par ≤ L →
      ∃ F : ℝ → ℝ → ℝ, CurrentCut w x y e M P D Z L par α φ F := by
  obtain ⟨D,v⟩ := common_bound w φ
  refine ⟨D,?_⟩
  intro L large
  have run (s : ℝ) (hs : s ∈ Icc 0 (2*π)) :
      Nonempty (AtPoint w x y e M P D Z L par α (s,φ)) :=
    pair_exists m hc hq ha (by linarith) large pos (v s hs).1 (v s hs).2
  refine ⟨fun s => if h : s ∈ Icc 0 (2*π)
    then transverse w x y (Classical.choice (run s h)) else 0,?_⟩
  intro s hs
  exact ⟨Classical.choice (run s hs),dite_eq_left hs⟩

/-- The normalized time integral uses the raw nonlinear current. The right limit precedes the angular integral, so no
measurability of the choice of planar solutions is required. -/
theorem current_cut_limit {φ : ℝ} {F : ℝ → ℝ → ℝ}
    (m : Shared x y M P) (hc : par.c = c) (hq : par.q = 0.01)
    (hz : 22 ≤ Z) (cap : P ≤ L) (pos : ∀ i, 0 ≤ α i)
    (f : CurrentCut w x y e M P D Z L par α φ F) (he : e ≠ 0) :
    (∀ s ∈ Icc 0 (2*π), Tendsto (averaged (F s)) (𝓝[>] 0)
      (𝓝 (coefficient w x y e (s,φ) / 3))) ∧
    (∫ s in (0:ℝ)..2*π, limUnder (𝓝[>] 0) (averaged (F s))) = launchImpulse w x y e 1 φ / 3 ∧
    |∫ s in (0:ℝ)..2*π, limUnder (𝓝[>] 0) (averaged (F s))| =
      1/12 * total x e * |Stress.meridional (torusMap w.v.R w.v.z) w.v.G φ| := by
  have k (s : ℝ) (hs : s ∈ Icc 0 (2*π)) :
      Tendsto (averaged (F s)) (𝓝[>] 0) (𝓝 (coefficient w x y e (s,φ) / 3)) := by
    obtain ⟨r,eq⟩ := f s hs
    obtain ⟨u,v,p⟩ := trace_selected w x y r m hc hq hz cap pos
    rw [eq]
    exact averaged_limit u v p
  have j : (∫ s in (0:ℝ)..2*π, limUnder (𝓝[>] 0) (averaged (F s))) =
      launchImpulse w x y e 1 φ / 3 := by
    rw [launchImpulse,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by positivity : (0:ℝ) ≤ 2*π)] at hs
    exact (k s hs).limUnder_eq
  refine ⟨k,j,?_⟩
  rw [j,abs_div,(launch_nonzero w x y he zero_lt_one φ).1,abs_of_pos (by norm_num : (0:ℝ)<3)]
  ring

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
