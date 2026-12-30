/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicFuel

/-! # Rotation defects measured in the uniform norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local Rel.Kernel.Local.Reaction


abbrev Action := Space ≃ₗᵢ[ℝ] Space

theorem kernel_rotate (P : Parameters) (e : Action) (x y : Space) :
    kernel P (e x,e y) = kernel P (x,y) := by
  have w : Rel.Kernel.nuclear P.c (Rel.Kernel.rotatePair e (x,y)) =
      Rel.Kernel.nuclear P.c (x,y) := by
    unfold Rel.Kernel.nuclear Rel.Kernel.energy
    rw [Rel.Kernel.labW_rotate,Rel.Kernel.flux_rotate]
  unfold Rel.Kernel.rotatePair at w
  simp only [kernel,scaledRate,Rel.Kernel.Local.accepted,quadratic,e.norm_map,w]

variable (e : Action) (Q : ℝ)

abbrev OrbitBall (Q : ℝ) := ↥(closedBall (0:Space) Q)

def gap {Y : ℝ → Space → ℝ} (c : Continuous (Function.uncurry Y))
    (t : ℝ) : C(OrbitBall Q,ℝ) :=
  ⟨fun x => Y t (e x.val) - Y t x.val,
    (c.comp (continuous_const.prodMk (e.continuous.comp continuous_subtypeVal))).sub
      (c.comp (continuous_const.prodMk continuous_subtypeVal))⟩

theorem gap_cont {Y : ℝ → Space → ℝ} (c : Continuous (Function.uncurry Y)) :
    Continuous (gap e Q c) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    (c.comp (continuous_fst.prodMk
      (e.continuous.comp (continuous_subtypeVal.comp continuous_snd)))).sub
      (c.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

theorem gap_deriv {Y D : ℝ → Space → ℝ} (c : Continuous (Function.uncurry Y))
    (g : Continuous (Function.uncurry D))
    (d : ∀ x t, HasDerivAt (fun s => Y s x) (D t x) t) (r : ℝ) :
    HasDerivAt (gap e Q c) (gap e Q g r) r :=
  uniform_derivative _ _ (gap_cont e Q g)
    (fun x t => (d (e x.val) t).sub (d x.val t)) r

theorem rotateBall {x : Space} (h : x ∈ closedBall (0:Space) Q) :
    e x ∈ closedBall (0:Space) Q :=
  mem_closedBall_zero_iff.mpr ((e.norm_map _).le.trans (mem_closedBall_zero_iff.mp h))

theorem gap_norm {Y : ℝ → Space → ℝ} (c : Continuous (Function.uncurry Y))
    (t : ℝ) (o : ∀ x ∉ closedBall (0:Space) Q, Y t x = 0) :
    normOne volume ((Y t ∘ e) - Y t) ≤
      volume.real (closedBall (0:Space) Q) * ‖gap e Q c t‖ := by
  have j : Integrable (Y t) := (show Continuous (Y t) from
    c.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
        (fun x hx => Classical.byContradiction fun h => hx (o x h)))
  unfold normOne
  have k : Integrable ((Y t ∘ e) - Y t) := ((e.measurePreserving.integrable_comp j.1).mpr j).sub j
  have l (x : Space) (h : x ∉ closedBall (0:Space) Q) :
      ‖((Y t ∘ e) - Y t) x‖ = 0 := by
    have m : e x ∉ closedBall (0:Space) Q := by
      simpa only [mem_closedBall_zero_iff,e.norm_map] using h
    simp only [Pi.sub_apply,Function.comp_apply,o x h,o _ m,sub_zero,norm_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero l]
  have d : (∫ x in closedBall (0:Space) Q, ‖((Y t ∘ e) - Y t) x‖) ≤
      ∫ _ in closedBall (0:Space) Q, ‖gap e Q c t‖ :=
    integral_mono_ae k.norm.integrableOn (integrableOn_const (measure_closedBall_lt_top.ne))
      ((ae_restrict_mem measurableSet_closedBall).mono fun x h =>
        (gap e Q c t).norm_coe_le_norm ⟨x,h⟩)
  rwa [setIntegral_const,smul_eq_mul] at d

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
