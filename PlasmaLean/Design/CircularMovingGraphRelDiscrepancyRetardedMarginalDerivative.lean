/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMarginal

/-! # Differentiation of a transverse average under oblique translations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet
variable (c : Coordinates) {ψ : ℝ × Space → ℝ}

theorem slice_shift (z : ℝ × ℝ) (v : Cone.Tangent) (s : ℝ) (d : ℝ × Space) :
    slice c z v + s • d =
      slice c (z + s • direction c d) (v + s • lateral (c.O d.2)) := by
  have e : stack (v + s • lateral (c.O d.2)) (z.2+s*(c.O d.2 2)) =
      stack v z.2 + s • c.O d.2 := by
    rw [← stack_lateral (c.O d.2)] at *
    rw [lateral_stack,stack_axis]
    unfold stack
    rw [← map_smul,← map_add]
    rfl
  refine Prod.ext rfl ?_
  change c.O.symm (stack v z.2) + c.origin + s • d.2 =
    c.O.symm (stack (v+s • lateral (c.O d.2)) (z.2+s*(c.O d.2 2))) + c.origin
  rw [e,map_add,map_smul,c.O.symm_apply_apply,add_right_comm]

theorem slice_int (s : Continuous ψ) (k : HasCompactSupport ψ) (z : ℝ × ℝ) :
    Integrable (fun v => ψ (slice c z v)) := by
  apply (s.comp ((slice_cont c).comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (k.isCompact.image (transverse_cont c))
  intro v hv
  exact image_eq_zero_of_notMem_tsupport (f:=ψ) fun h => hv ⟨_,h,(slice_proj c z v).2⟩

theorem marginal_deriv (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) (z : ℝ × ℝ)
    (d : ℝ × Space) :
    HasDerivAt (fun u : ℝ => marginal c ψ (z + u • direction c d))
      (marginal c (component ψ d) z) 0 := by
  let H (u : ℝ) (v : Cone.Tangent) := slice c z v + u • d
  let F (u : ℝ) (v : Cone.Tangent) := ψ (H u v)
  let F' (u : ℝ) (v : Cone.Tangent) := component ψ d (H u v)
  have ch (u : ℝ) : Continuous (H u) :=
    ((slice_cont c).comp (continuous_const.prodMk continuous_id)).add continuous_const
  let K := (fun x : (ℝ × Space) × ℝ => transverse c (x.1 - x.2 • d)) ''
    (tsupport (component ψ d) ×ˢ Icc (-1:ℝ) 1)
  have cp : IsCompact K := ((component_compact k d).isCompact.prod isCompact_Icc).image
    ((transverse_cont c).comp (continuous_fst.sub (continuous_snd.smul continuous_const)))
  obtain ⟨B,b⟩ := (component_compact k d).exists_bound_of_continuous (component_cont s d)
  have major (v : Cone.Tangent) (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
      ‖F' u v‖ ≤ K.indicator (fun _ => B) v := by
    by_cases h : v ∈ K
    · rw [indicator_of_mem h]; exact b _
    rw [indicator_of_notMem h]
    have e : F' u v = 0 := by
      apply image_eq_zero_of_notMem_tsupport (f:=component ψ d)
      intro q
      apply h
      refine ⟨(H u v,u),⟨q,hu⟩,?_⟩
      change transverse c (slice c z v + u • d - u • d) = v
      rw [add_sub_cancel_right,(slice_proj c z v).2]
    rw [e,norm_zero]
  have j : Integrable (F 0) := by simpa [F,H] using slice_int c s.continuous k z
  have e (v : Cone.Tangent) (u : ℝ) : HasDerivAt (fun a => F a v) (F' u v) u := by
    have h := ((hasDerivAt_id' u).smul_const d).const_add (slice c z v)
    rw [one_smul] at h
    exact (s.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u h
  have g := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=F) (F':=F') (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one)
    (Eventually.of_forall fun u => (s.continuous.comp (ch u)).aestronglyMeasurable) j
    ((component_cont s d).comp (ch 0)).aestronglyMeasurable (Eventually.of_forall major)
    ((integrableOn_const cp.measure_lt_top.ne).integrable_indicator cp.measurableSet)
    (Eventually.of_forall fun v u _ => e v u)).2
  have eq (u : ℝ) : (∫ v, F u v) = marginal c ψ (z + u • direction c d) := by
    simp only [F,H,slice_shift]
    exact integral_add_right_eq_self
      (fun v => ψ (slice c (z + u • direction c d) v)) _
  simp_rw [eq] at g
  simpa only [F',H,zero_smul,add_zero,marginal] using g
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
