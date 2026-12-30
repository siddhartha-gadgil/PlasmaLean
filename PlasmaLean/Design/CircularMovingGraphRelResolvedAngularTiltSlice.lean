/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPoint

/-! # Calculus on a meridian strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

def slice (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ z in (-1:ℝ)..1, f t z
def cost (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, slice f s

variable {f g : ℝ → ℝ → ℝ}

theorem at_time (a : Continuous (Function.uncurry f)) (t : ℝ) :
    Continuous (f t) :=
  a.comp (f := fun z : ℝ => (t,z)) (continuous_const.prodMk continuous_id)

theorem continuous_slice (a : Continuous (Function.uncurry f)) :
    Continuous (slice f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous a continuous_const

theorem der_slice (a : Continuous (Function.uncurry f)) (b : Continuous (Function.uncurry g))
    (d : ∀ t z, HasDerivAt (fun s => f s z) (g t z) t) (t : ℝ) :
    HasDerivAt (slice f) (slice g t) t := by
  obtain ⟨M,u⟩ := ((isCompact_Icc (a:=t-1) (b:=t+1)).prod
    (isCompact_uIcc (a:=(-1:ℝ)) (b:=1))).exists_bound_of_continuousOn b.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=g) (bound:=fun _ => M) (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
    (Eventually.of_forall fun s => (at_time a s).aestronglyMeasurable)
    ((at_time a t).intervalIntegrable _ _) (at_time b t).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun z hz s hs => u (s,z) ⟨hs,uIoc_subset_uIcc hz⟩
  exact Eventually.of_forall fun z _ s _ => d s z

theorem slice_add (a : Continuous (Function.uncurry f)) (b : Continuous (Function.uncurry g))
    (t : ℝ) : slice (fun t z => f t z + g t z) t = slice f t + slice g t :=
  intervalIntegral.integral_add ((at_time a t).intervalIntegrable _ _)
    ((at_time b t).intervalIntegrable _ _)

theorem slice_mul (f : ℝ → ℝ → ℝ) (c t : ℝ) :
    slice (fun t z => c * f t z) t = c * slice f t :=
  intervalIntegral.integral_const_mul ..

theorem cost_add (a : Continuous (Function.uncurry f)) (b : Continuous (Function.uncurry g))
    (t : ℝ) : cost (fun t z => f t z + g t z) t = cost f t + cost g t := by
  unfold cost
  simp_rw [slice_add a b]
  exact intervalIntegral.integral_add ((continuous_slice a).intervalIntegrable _ _)
    ((continuous_slice b).intervalIntegrable _ _)

theorem cost_mul (f : ℝ → ℝ → ℝ) (c t : ℝ) :
    cost (fun t z => c * f t z) t = c * cost f t := by
  unfold cost
  simp_rw [slice_mul]
  exact intervalIntegral.integral_const_mul ..

theorem slice_mono (a : Continuous (Function.uncurry f)) (b : Continuous (Function.uncurry g))
    (t : ℝ) (h : ∀ z ∈ Icc (-1:ℝ) 1, f t z ≤ g t z) :
    slice f t ≤ slice g t :=
  intervalIntegral.integral_mono_on (by norm_num) ((at_time a t).intervalIntegrable _ _)
    ((at_time b t).intervalIntegrable _ _) h

theorem cost_mono (a : Continuous (Function.uncurry f)) (b : Continuous (Function.uncurry g))
    {t : ℝ} (p : 0 ≤ t) (h : ∀ s, ∀ z ∈ Icc (-1:ℝ) 1, f s z ≤ g s z) :
    cost f t ≤ cost g t :=
  intervalIntegral.integral_mono_on p ((continuous_slice a).intervalIntegrable _ _)
    ((continuous_slice b).intervalIntegrable _ _) (fun s _ => slice_mono a b s (h s))

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
