/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularPhase
public import PlasmaLean.Design.CircularCubicMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The quadratic and cubic corrections give a local change of coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Topology
open scoped ENat

variable {Q H : Plane → Plane}

theorem chart_zero (hq : QuadraticMap Q) (hh : CubicMap H) : chart Q H 0 = 0 := by
  have h1 : Q 0 = 0 := by simpa using quadratic_smul hq 0 0
  have h2 : H 0 = 0 := by simpa using hh.scale 0 0
  simp [chart,h1,h2]

theorem chart_smooth (hq : QuadraticMap Q) (hh : CubicMap H) (n : WithTop ℕ∞) :
    ContDiff ℝ n (chart Q H) := by
  obtain ⟨a,b,c,d,h⟩ := hh
  have q : ContDiff ℝ n Q := by
    rw [funext hq]
    fun_prop
  have u : ContDiff ℝ n H := by
    rw [funext h]
    fun_prop
  exact (contDiff_id.add q).add u

/-- The straightening coordinates preserve the tangent space at zero. -/
theorem chart_strict (hq : QuadraticMap Q) (hh : CubicMap H) :
    HasStrictFDerivAt (chart Q H) (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) 0 := by
  have d := (chart_smooth hq hh 1).hasStrictFDerivAt (x := 0) (by norm_num)
  suffices h : fderiv ℝ (chart Q H) 0 =
      (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) from h ▸ d
  apply ContinuousLinearMap.ext
  intro z
  have line : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const z
  have cm : HasFDerivAt (chart Q H) (fderiv ℝ (chart Q H) 0) ((0:ℝ) • z) := by
    simpa using d.hasFDerivAt
  apply (cm.comp_hasDerivAt (0:ℝ) line).unique
  have h2 := ((hasDerivAt_id' (0:ℝ)).pow 2).smul_const (Q z)
  have h3 := ((hasDerivAt_id' (0:ℝ)).pow 3).smul_const (H z)
  simpa [Function.comp_def,Pi.add_def,chart,quadratic_smul hq,hh.scale] using (line.add h2).add h3

/-- The chart restricts to a homeomorphism between open neighborhoods of zero. -/
theorem chart_homeomorph (hq : QuadraticMap Q) (hh : CubicMap H) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (e : Plane → Plane) = chart Q H ∧
      (0:Plane) ∈ e.source ∧ (0:Plane) ∈ e.target := by
  have h := chart_strict hq hh
  exact ⟨h.toOpenPartialHomeomorph _,rfl,h.mem_toOpenPartialHomeomorph_source,
    by simpa only [chart_zero hq hh] using h.image_mem_toOpenPartialHomeomorph_target⟩

theorem chart_local (hq : QuadraticMap Q) (hh : CubicMap H) :
    chart Q H 0 = 0 ∧ ∃ s ∈ 𝓝 (0:Plane), Set.InjOn (chart Q H) s := by
  obtain ⟨e,he,hs,_⟩ := chart_homeomorph hq hh
  exact ⟨chart_zero hq hh,e.source,e.open_source.mem_nhds hs,he ▸ e.injOn⟩

end PlasmaLean.Circular.Construction.Flow
