/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPicardConstruction
public import PlasmaLean.Design.CircularPolarUnwrap
public import PlasmaLean.Design.CircularAnalyticError

/-! # Analyticity of the normalized twist error on the open action strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

variable {p : Poly} {F : Flow p (2*π)} {A B τ s : ℝ} {Z : ℝ → Plane}

theorem RegularLaunch.inside {e : OpenPartialHomeomorph Plane Plane} {y : Plane}
    (h : F.RegularLaunch e y) : y ∈ F.LaunchDomain := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h.2.2.2.2] with z hz
  refine ⟨hz.1,?_⟩
  intro t ht
  obtain ⟨der,rad,ang⟩ := hz.2 t ht
  exact ⟨der,speed_analytic rad (lt_trans (by norm_num) ang)⟩

theorem SectionLift.error_analytic (l : SectionLift F A B τ s Z)
    (ha : 0 < A) (hb : 0 < B) (ht : τ ≠ 0) (hs : s ≠ 0) :
    AnalyticOnNhd ℝ l.E (univ ×ˢ Ioo (1:ℝ) 5) := by
  intro x hx
  have hi := Ioo_subset_Icc_self hx.2
  have good := l.regular x hi
  let P := fun y => s • polarPoint A B y
  have ap : AnalyticAt ℝ P x :=
    (show AnalyticAt ℝ (fun _ : Plane => s) x from analyticAt_const).smul
      (polar_analytic A B x (zero_lt_one.trans_le hi.1))
  have ay := (l.inverse x hi).comp (f := P) ap
  have ar := (F.return_analytic _ good.inside).comp (f := l.e.symm ∘ P) ay
  have ae := good.1.comp (f := F.returnMap ∘ l.e.symm ∘ P) ar
  have nh : univ ×ˢ Icc (1:ℝ) 5 ∈ 𝓝 x :=
    prod_mem_nhds univ_mem (Icc_mem_nhds hx.2.1 hx.2.2)
  apply analytic_error hs
  apply polar_unwrap ha hb ((twist_derivative ht hs l.sm).1.continuousAt nh) (l.rep x hi).2.2.1
  apply ((show AnalyticAt ℝ (fun _ : Plane => s⁻¹) x from analyticAt_const).smul ae).congr
  filter_upwards [nh] with y hy
  change s⁻¹ • l.e (F.returnMap (l.e.symm (s • polarPoint A B y))) = _
  rw [(l.rep y hy.2).2.2.2,inv_smul_smul₀ hs]

end PlasmaLean.Circular.Construction.Flow
