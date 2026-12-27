/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlipLimit

/-! # Differentiable conserving plasma paths in the uniform norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

section Rates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized increment of a physical path, filled in at zero by the derivative. -/
def slipRate (A : ℝ → Space → E) (r : ℝ) (x : Space) : E :=
  dslope (fun t => A t x) 0 r

/-- Exact reconstruction including at parameter zero. -/
theorem slipRate_eq (A : ℝ → Space → E) (r : ℝ) (x : Space) :
    A 0 x + r • slipRate A r x = A r x := by
  have e := sub_smul_dslope (fun t => A t x) 0 r
  rw [sub_zero] at e
  rw [slipRate, e, add_sub_cancel]

/-- The rate at zero is the pointwise derivative. -/
theorem slipRate_zero (A : ℝ → Space → E) (x : Space) :
    slipRate A 0 x = deriv (fun t => A t x) 0 := dslope_same _ _

/-- A derivative in the uniform norm on the compact cell gives the joint
continuity of the relative rate. The representative only matters on the cell. -/
theorem slipRate_cont {K : Set Space} [CompactSpace ↥K] {S : Set ℝ}
    {A : ℝ → Space → E} {a : ℝ → C(↥K, E)} (hs : S ∈ 𝓝 (0 : ℝ))
    (ca : ContinuousOn a S) (da : DifferentiableAt ℝ a 0)
    (ea : ∀ t ∈ S, ∀ x : K, A t x = a t x) :
    ContinuousOn (Function.uncurry (slipRate A)) (S ×ˢ K) := by
  have cd := (continuousOn_dslope hs).mpr ⟨ca, da⟩
  let I := S ×ˢ K
  let t := fun y : I => y.val.1
  let x := fun y : I => (⟨y.val.2, y.property.2⟩ : K)
  have ct : Continuous t := continuous_subtypeVal.fst
  have cx : Continuous x := continuous_subtypeVal.snd.subtype_mk _
  have c := (cd.comp_continuous ct (fun y => y.property.1)).eval cx
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine c.congr fun y => ?_
  change dslope a 0 (t y) (x y) = dslope (fun s => A s (x y)) 0 (t y)
  have ev : (fun s => A s (x y)) =ᶠ[𝓝 0] (fun s => a s (x y)) := by
    filter_upwards [hs] with s h using ea s h _
  by_cases z : t y = 0
  · rw [z, dslope_same, dslope_same, ev.deriv_eq]
    exact ((ContinuousMap.evalCLM ℝ (x y)).hasFDerivAt.comp_hasDerivAt 0
      da.hasDerivAt).deriv.symm
  rw [dslope_of_ne _ z, dslope_of_ne _ z, slope_def_module, slope_def_module,
    smul_apply, sub_apply, ea _ y.property.1, ea 0 (mem_of_mem_nhds hs)]

end Rates

variable {D : Set Space} {s : ℝ}

/-- A conserved scalar integral has vanishing normalized increments,
including the actual derivative at zero. -/
theorem slip_scalar_moment (cp : IsCompact (closure D)) (md : MeasurableSet D) (ps : 0 < s)
    {f R : ℝ → Space → ℝ} {g : Space → ℝ} (cg : ContinuousOn g (closure D))
    (cr : ContinuousOn (Function.uncurry R) (closedBall 0 s ×ˢ closure D))
    (e : ∀ r, ∀ x ∈ D, f r x = g x + r * R r x)
    (same : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, f r x) = (∫ x in D, g x)) :
    (∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, R r x) = 0) ∧ (∫ x in D, R 0 x) = 0 := by
  have ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, R r x) = 0 := by
    filter_upwards [same, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℝ) ps)] with r eq nr hr
    have c : ContinuousOn (R r) (closure D) :=
      cr.comp ((continuous_const (y := r)).prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hr, hx⟩)
    have ig : IntegrableOn g D volume := (cg.integrableOn_compact cp).mono_set subset_closure
    have ir : IntegrableOn (R r) D volume := (c.integrableOn_compact cp).mono_set subset_closure
    have id : (∫ x in D, f r x) = (∫ x in D, g x) + r * (∫ x in D, R r x) := by
      rw [← integral_const_mul, ← integral_add ig (ir.const_mul r)]
      exact setIntegral_congr_fun md (e r)
    rw [eq, eq_comm, add_eq_left] at id
    exact (mul_eq_zero.mp id).resolve_left nr
  refine ⟨ev, ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((compact_limit cp md ps cr).mono_left nhdsWithin_le_nhds) tendsto_const_nhds ev

/-- Differentiating a conserved magnetic pairing uses a continuous test
on the closed cell. Both the field itself and the gradient test are allowed. -/
theorem slip_field_moment (cp : IsCompact (closure D)) (md : MeasurableSet D) (ps : 0 < s)
    {A : ℝ → Space → Space} {B W : Space → Space}
    (cb : ContinuousOn B (closure D)) (cw : ContinuousOn W (closure D))
    (cr : ContinuousOn (Function.uncurry (slipRate A)) (closedBall 0 s ×ˢ closure D))
    (e : EqOn (A 0) B D)
    (same : ∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪W x, A r x⟫) = (∫ x in D, ⟪W x, B x⟫)) :
    (∀ᶠ r in 𝓝[≠] (0 : ℝ), (∫ x in D, ⟪W x, slipRate A r x⟫) = 0) ∧
      (∫ x in D, ⟪slipRate A 0 x, W x⟫) = 0 := by
  have c : ContinuousOn (fun y : ℝ × Space => W y.2) (closedBall 0 s ×ˢ closure D) :=
    cw.comp continuous_snd.continuousOn (fun _ h => h.2)
  have z := slip_scalar_moment cp md ps (f := fun r x => ⟪W x, A r x⟫)
    (R := fun r x => ⟪W x, slipRate A r x⟫) (cw.inner (𝕜 := ℝ) cb) (c.inner cr)
    (fun r x hx => by
      rw [← slipRate_eq A r x, e hx, inner_add_right, real_inner_smul_right]) same
  exact ⟨z.1, by simpa only [real_inner_comm (W _) (slipRate A 0 _)] using z.2⟩

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
