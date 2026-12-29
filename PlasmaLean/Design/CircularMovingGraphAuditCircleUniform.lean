/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditCircleGreen
public import PlasmaLean.Design.CircularMovingGraphAuditCircleFrame

/-! # Area-normalized circles converge uniformly to the signed dipole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
open Set Filter Topology Fields MeasureTheory Real
open Forms Vacuum PhaseData CoilControl CoilControl.SmoothBoundary
open scoped RealInnerProductSpace ContDiff

variable {K : Set Space} [CompactSpace ↥K] {μ : ℝ} {n : ℕ}

omit [CompactSpace ↥K] in
theorem smooth {y : Space} (hy : y ∉ K) (u v : Space) (μ : ℝ)
    (x : Space) (hx : x ∈ K) : ContDiffAt ℝ ∞ (dipole μ y u v) x :=
  (divided_regular μ y u v (show x ≠ y from fun e => hy (e ▸ hx))).comp
      x (contDiffAt_const.prodMk contDiffAt_id)

/-- For any prescribed orthonormal pair, the reference circles are embedded,
miss K for all sufficiently small positive radii and have the claimed uniform
limit, with the sign determined by the order of the two basis vectors. -/
theorem shrinking {y u v : Space} (hy : y ∉ K) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ort : ⟪u,v⟫ = 0) (μ : ℝ) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), LoopOK K (ringPath y u v r) ∧ Round (ringPath y u v r)) ∧
    TendstoUniformlyOn (fun r : ℝ => (π * r ^ 2)⁻¹ •
      filamentField μ 1 (ringPath y u v r) 0 (2*π))
      ((-μ) • moment y (cross u v)) (𝓝[>] 0) K := by
  have ind := basis hu hv ort
  refine ⟨?_, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  · filter_upwards [self_mem_nhdsWithin,small_rings hy ind] with r hr h
    exact ⟨h,⟨y,u,v,r,hr,hu,hv,ort,rfl⟩⟩
  intro ε ep
  have t := ((observe K 0).continuous.tendsto _).comp
    ((ring_limit μ 0 hy ind).const_smul (1 / π))
  filter_upwards [Metric.tendsto_nhds.mp t ε ep,small_rings hy ind] with r hr ok
  intro x hx
  let z : K := ⟨x,hx⟩
  rw [dist_comm,dist_eq_norm] at hr
  rw [dist_eq_norm]
  have e := (((ContinuousMap.norm_le _ (norm_nonneg _)).mp le_rfl z).trans_lt hr)
  simp only [Function.comp_apply,map_smul,sub_apply,smul_apply,
    values (ok.smooth μ 1),values (smooth hy u v μ)] at e
  have ne : x ≠ y := fun he => hy (he ▸ hx)
  have h := normalization ne u v μ 1
  rw [one_smul] at h
  simp only [Pi.smul_apply,h]
  rw [smul_smul,show 1/π * (r⁻¹ * r⁻¹) = (π * r ^ 2)⁻¹ by simp [sq,mul_comm]] at e
  exact e

/-- The shrinking circles can be oriented for every unit normal. -/
theorem normal {y d : Space} (hy : y ∉ K) (hd : ‖d‖ = 1) (μ : ℝ) :
    ∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫ = 0 ∧ cross u v = d ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), LoopOK K (ringPath y u v r) ∧ Round (ringPath y u v r)) ∧
      TendstoUniformlyOn (fun r : ℝ => (π * r ^ 2)⁻¹ •
        filamentField μ 1 (ringPath y u v r) 0 (2*π))
        ((-μ) • moment y d) (𝓝[>] 0) K := by
  obtain ⟨u,v,hu,hv,ort,rfl⟩ := oriented hd
  exact ⟨u,v,hu,hv,ort,rfl,shrinking hy hu hv ort μ⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.CircleAudit
