/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitShell

/-! # Positive radial variation along a differentiable particle path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
namespace Crossing
variable {U : Space} {ρ t l a b : ℝ} {n : ℕ}

def cost (U : Space) (ρ : ℝ) (n : ℕ) (x v : Space) :=
  slope ρ n ‖x-U‖ * max ⟪v,x-U⟫ 0

theorem cost_nonneg (U : Space) (ρ : ℝ) (n : ℕ) (x v : Space) :
    0 ≤ cost U ρ n x v := mul_nonneg (slope_nonneg _ _ _) (le_max_right _ _)

theorem cost_cont (U : Space) (ρ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (cost U ρ n)) :=
  ((slope_cont ρ n).comp (continuous_fst.sub continuous_const).norm).mul
    ((continuous_snd.inner (𝕜:=ℝ) (continuous_fst.sub continuous_const)).max continuous_const)

variable {X V : ℝ → Space}

theorem derivative (U : Space) (ρ : ℝ) (n : ℕ) (j : HasDerivAt X (V t) t) :
    HasDerivAt (fun t => gate ρ n (‖X t-U‖^2)) (slope ρ n ‖X t-U‖ * ⟪V t,X t-U⟫) t := by
  have p := ((gate_smooth ρ n).differentiable one_ne_zero (‖X t-U‖^2)).hasDerivAt
  have z := p.comp t (j.sub_const U).norm_sq
  rw [slope,real_inner_comm,mul_comm (2:ℝ) (deriv _ _),mul_assoc]
  exact z

private theorem integrate {f g h : ℝ → ℝ} (o : a ≤ b)
    (u : ContinuousOn f (Icc a b)) (s : ContinuousOn g (Icc a b)) (k : ContinuousOn h (Icc a b))
    (e : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (m : ∀ t, g t ≤ h t) :
    f b - f a ≤ ∫ t in Ioc a b, h t := by
  have w := s.intervalIntegrable_of_Icc o (μ:=volume)
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le o u e w
  rw [intervalIntegral.integral_of_le o] at l
  refine l.symm.trans_le (setIntegral_mono_on (g:=h)
    ((s.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    ((k.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun t _ => m t))

private theorem signed_cont (U : Space) (ρ : ℝ) (n : ℕ) :
    Continuous (fun z : Space × Space => slope ρ n ‖z.1-U‖ * ⟪z.2,z.1-U⟫) :=
  ((slope_cont ρ n).comp (continuous_fst.sub continuous_const).norm).mul
    (continuous_snd.inner (𝕜:=ℝ) (continuous_fst.sub continuous_const))

private theorem function_cont (U : Space) (ρ : ℝ) (n : ℕ) :
    Continuous (fun x : Space => gate ρ n (‖x-U‖^2)) :=
  (gate_smooth ρ n).continuous.comp ((continuous_id.sub continuous_const).norm.pow 2)

theorem advance (U : Space) (ρ : ℝ) (n : ℕ) (o : a ≤ b)
    (d : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t)
    (c : ContinuousOn V (Icc a b)) :
    gate ρ n (‖X b-U‖^2) - gate ρ n (‖X a-U‖^2) ≤
      ∫ t in Ioc a b, cost U ρ n (X t) (V t) := by
  have u : ContinuousOn X (Icc a b) := fun t i => (d t i).continuousWithinAt
  let f := fun t => gate ρ n (‖X t-U‖^2)
  let g := fun t => slope ρ n ‖X t-U‖ * ⟪V t,X t-U⟫
  have h := (function_cont U ρ n).comp_continuousOn u
  have s := (signed_cont U ρ n).comp_continuousOn (u.prodMk c)
  have k := (cost_cont U ρ n).comp_continuousOn (u.prodMk c)
  have e : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t := by
    intro t i
    exact derivative U ρ n ((d t (Ioo_subset_Icc_self i)).hasDerivAt (Icc_mem_nhds i.1 i.2))
  apply integrate o h s k e
  intro t
  exact mul_le_mul_of_nonneg_left (le_max_left ⟪V t,X t-U⟫ 0) (slope_nonneg ρ n ‖X t-U‖)

end Crossing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
