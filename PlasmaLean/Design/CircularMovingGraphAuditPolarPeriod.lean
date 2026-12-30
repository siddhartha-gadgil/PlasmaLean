/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPolarShell

/-! # The positive meridian has angular period two pi in every normalized chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open PlasmaLean.Circular.Construction.Flow.Persist
open Stress Fields.QSRank SmoothBoundary Forms Control Newtonian
open InnerProductSpace Module Frequency CurvedFace
open scoped ContDiff Convolution
namespace PeriodAudit
open CoilControl.Newton TraceAudit ShapeAudit ShapeDerivative TraceProduct
open Contract

namespace Polar

theorem coordinates {R z Θ : ℝ → ℝ → ℝ}
    (a : PoloidalAngle R z (fun _ => 1) (fun _ => 0) Θ)
    (pos : ∀ s t, 0 < R s t) (s t θ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ den θ (torusMap R z (s,t)) = r * cos (Θ s t - θ) ∧
      num θ (torusMap R z (s,t)) = r * sin (Θ s t - θ) := by
  obtain ⟨r,p,u,v⟩ := a.polar s t
  rw [sub_zero] at v
  have x : radial (torusMap R z (s,t)) = R s t - 1 := by
    change √((R s t * cos t)^2 + (R s t * sin t)^2) - 1 = _
    rw [show (R s t * cos t)^2 + (R s t * sin t)^2 = R s t ^ 2 by
      linear_combination (R s t)^2 * Real.sin_sq_add_cos_sq t,Real.sqrt_sq (pos s t).le]
  have y : height (torusMap R z (s,t)) = z s t := rfl
  refine ⟨r,p,?_,?_⟩
  · rw [den,x,u,y,v,Real.cos_sub]
    ring
  rw [num,x,u,y,v,Real.sin_sub]
  ring

variable {i : CurvedFace} {A : Space → Space} {Θ : ℝ → ℝ → ℝ}

theorem derivative (a : PoloidalAngle i.R i.z (fun _ => 1) (fun _ => 0) Θ)
    (pos : ∀ s t, 0 < i.R s t) (eq : ∀ q, A (i.toTestFace.map q) = field (i.toTestFace.map q))
    (s t : ℝ) :
    HasDerivAt (fun b => Θ b t)
      ⟪A (i.toTestFace.map (s,t)),fderiv ℝ i.toTestFace.map (s,t) (1,0)⟫ s := by
  let θ := Θ s t
  let T := fun b : ℝ => i.toTestFace.map (b,t)
  have e : (fun b => Θ b t) =ᶠ[𝓝 s] chart θ ∘ T := by
    have c : Continuous (fun b => Θ b t - θ) :=
      (a.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have h : Θ s t - θ ∈ Ioo (-(π/2)) (π/2) := by
      simp [θ,pi_pos]
    filter_upwards [c.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)] with b hb
    obtain ⟨r,p,x,y⟩ := coordinates a pos b t θ
    change Θ b t = θ + arctan (num θ (torusMap i.R i.z (b,t)) / den θ (torusMap i.R i.z (b,t)))
    rw [y,x,mul_div_mul_left _ _ p.ne',← Real.tan_eq_sin_div_cos,Real.arctan_tan hb.1 hb.2]
    ring
  have m : T s ∈ domain := by
    change 0 < (i.R s t * cos t)^2 + (i.R s t * sin t)^2
    rw [show (i.R s t * cos t)^2 + (i.R s t * sin t)^2 = i.R s t ^ 2 by
      linear_combination (i.R s t)^2 * Real.sin_sq_add_cos_sq t]
    exact sq_pos_of_pos (pos s t)
  obtain ⟨r,p,x,_⟩ := coordinates a pos s t θ
  have ne : den θ (T s) ≠ 0 := by
    change den θ (torusMap i.R i.z (s,t)) ≠ 0
    rw [x,show Θ s t - θ = 0 from sub_self _,Real.cos_zero,mul_one]
    exact p.ne'
  have u : HasDerivAt (fun b : ℝ => (b,t)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  have v := (i.periodic_c2.contDiff_torusMap.differentiable (by norm_num) (s,t)).hasFDerivAt
  rw [eq,field,toDual_symm_apply]
  exact ((local_chart m ne).2.comp_hasDerivAt s
    (v.comp_hasDerivAt s u)).congr_of_eventuallyEq e

theorem period (h : ReferenceAudit.Normalized i.R i.z)
    (pos : ∀ s t, 0 < i.R s t) (c : ContDiff ℝ 1 A)
    (eq : ∀ q, A (i.toTestFace.map q) = field (i.toTestFace.map q)) (t : ℝ) :
    Stress.meridional i.toTestFace.map A t = 2*π := by
  obtain ⟨Θ,a⟩ := h
  have f : ContDiff ℝ 2 i.toTestFace.map := i.periodic_c2.contDiff_torusMap
  have k := f.continuous_fderiv (by norm_num)
  rw [Stress.meridional,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b => Θ b t) (fun b _ => derivative a pos eq b t)]
  · simpa only [zero_add,add_sub_cancel_right,add_sub_cancel_left] using
      congrArg (fun x => x - Θ 0 t) (a.wind_θ 0 t)
  apply Continuous.intervalIntegrable
  exact (c.continuous.comp (f.continuous.comp (continuous_id.prodMk continuous_const))).inner
    ((k.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)

end Polar

end PeriodAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
