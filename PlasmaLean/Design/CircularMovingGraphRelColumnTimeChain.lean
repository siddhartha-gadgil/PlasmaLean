/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageTrace

/-! # The temporal chain rule for two weak kinetic averages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T x y : ℝ} {f r g s : ℝ → ℝ}

namespace Trace

theorem lipschitz (v : Trace T x f r) :
    ∃ K, LipschitzOnWith K (representative x r) (Icc 0 T) :=
  rep_lipschitz x v.time v.rate v.bound

theorem derivative (v : Trace T x f r) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (representative x r) (r t) t :=
  rep_derivative _ v.time v.rate

/-- The two representatives may have unrelated exceptional times. Only
their launch values are needed pointwise. -/
theorem pair (v : Trace T x f r) (w : Trace T y g s)
    {φ : ℝ × ℝ × ℝ → ℝ} (c : ContDiff ℝ 1 φ) :
    let F := fun t => fderiv ℝ φ (t,f t,g t) (1,r t,s t)
    IntegrableOn F (Ioc 0 T) ∧
      (∫ t in Ioc 0 T, F t) =
      φ (T,representative x r T,representative y s T) - φ (0,x,y) := by
  intro F
  let u (t : ℝ) := (t,representative x r t,representative y s t)
  obtain ⟨_,i⟩ := v.lipschitz
  obtain ⟨_,j⟩ := w.lipschitz
  have l : ∃ k, LipschitzOnWith k u (Icc 0 T) :=
    ⟨_,LipschitzWith.id.lipschitzOnWith.prodMk (i.prodMk j)⟩
  obtain ⟨k,h⟩ := l
  obtain ⟨_,q⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn h.continuousOn)
    c.locallyLipschitz.locallyLipschitzOn
  have a := q.comp h (mapsTo_image u _)
  rw [← uIcc_of_le v.time] at a
  have m := a.absolutelyContinuousOnInterval
  have e : F =ᵐ[volume.restrict (Ioc 0 T)] deriv (φ ∘ u) := by
    filter_upwards [v.path,w.path,v.derivative,w.derivative] with t f₀ g₀ dr ds
    have b : HasDerivAt u (1,r t,s t) t := (hasDerivAt_id' t).prodMk (dr.prodMk ds)
    rw [show F t = fderiv ℝ φ (u t) (1,r t,s t) by simp only [u,F,f₀,g₀] ]
    exact ((c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t b).deriv.symm
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le v.time).mp
    m.intervalIntegrable_deriv).congr e.symm,?_⟩
  rw [integral_congr_ae e,← intervalIntegral.integral_of_le v.time,m.integral_deriv_eq_sub]
  simp only [Function.comp_apply,u,rep_initial]

end Trace

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
