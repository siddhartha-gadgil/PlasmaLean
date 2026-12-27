/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAugmented
public import PlasmaLean.Design.CircularMovingGraphHaarFlow
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Phase-volume invariance for a fixed modal voltage -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}

/-- Fixing a modal voltage in the augmented system. -/
theorem force_smooth (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ) (k : ℝ) (z : V) :
    ContDiff ℝ 1 (force B ψ k z) :=
  ((augmented_smooth c s k).comp (contDiff_const (c := z) |>.prodMk contDiff_id)).snd

/-- Cyclicity reduces the trace to its two diagonal blocks. -/
private theorem block_trace (L : PhasePoint →ₗ[ℝ] PhasePoint) :
    LinearMap.trace ℝ PhasePoint L =
      LinearMap.trace ℝ Space ((LinearMap.fst ℝ Space Space).comp (L.comp (LinearMap.inl ℝ Space Space))) +
      LinearMap.trace ℝ Space ((LinearMap.snd ℝ Space Space).comp (L.comp (LinearMap.inr ℝ Space Space))) := by
  rw [LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' _
    (LinearMap.snd ℝ Space Space),← map_add]
  congr 1
  apply LinearMap.ext
  intro y
  change L y = L (y.1,0) + L (0,y.2)
  rw [← map_add]; simp

/-- The position block vanishes. Only the skew magnetic term contributes
to the velocity block, independently of the electric potential. -/
theorem force_trace (c : ContDiff ℝ 1 B) (s : ContDiff ℝ 2 ψ) (k : ℝ) (z : V) (y : PhasePoint) :
    LinearMap.trace ℝ PhasePoint (fderiv ℝ (force B ψ k z) y).toLinearMap = 0 := by
  have d := ((force_smooth c s k z).differentiable one_ne_zero y).hasFDerivAt
  have dx (w : Space) : (fderiv ℝ (force B ψ k z) y (w,0)).1 = 0 := by
    have p := d.fst
    exact DFunLike.congr_fun (p.unique (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt) (w,0)
  have dv (w : Space) : (fderiv ℝ (force B ψ k z) y (0,w)).2 = k • cross w (B y.1) := by
    let L := crossBilinear.flip (B y.1)
    have h := d.snd.comp y.2
      ((hasFDerivAt_const y.1 y.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) y.2))
    have a := (L.hasFDerivAt (x := y.2)).sub_const ((fderiv ℝ ψ y.1).adjoint z)
    exact DFunLike.congr_fun (h.unique (a.const_smul k)) w
  rw [block_trace,LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ Space),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ Space)]
  simp only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,
    LinearMap.fst_apply,LinearMap.snd_apply,ContinuousLinearMap.coe_coe,dx,dv,inner_zero_right,
    real_inner_smul_right,inner_cross_left_self,mul_zero,Finset.sum_const_zero,zero_add]

/-- An all-time solution preserves the product of physical position and velocity volume. -/
theorem ModalFlow.preserves_of_ode (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V)
    (ode : ∀ y t, HasDerivAt (fun u => F.run z u y) (force B ψ (q/m) z (F.run z t y)) t)
    (t : ℝ) : MeasurePreserving (F.run z t) ((volume : Measure Space).prod volume)
      ((volume : Measure Space).prod volume) :=
  haar_flow _ (force_smooth c s _ z) (F.start z) ode (force_trace c s _ z) t

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
