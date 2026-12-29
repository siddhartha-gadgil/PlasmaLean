/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterWindow

/-! # Kinematics and orientation of the fixed-wall radial comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}


namespace Ray
variable (a : Ray E W R V δ M)
include a

theorem base : R 0 = Homeomorph.refl _ := by
  have h := a.charts 0 ⟨neg_lt_zero.mpr a.positive,a.positive⟩
  ext1 x
  rw [h.chart,zero_smul,Pi.zero_apply,add_zero]
  rfl

theorem applied (hs : s ∈ Ioo (-δ) δ) (hx : x ∈ closure E) : R s x = (1+s) • x := by
  rw [(a.charts s hs).chart,Pi.smul_apply,a.identity hx,add_smul,one_smul,id]

theorem rate (hs : s ∈ Ioo (-δ) δ) : Material.velocity R s = V := by
  funext x
  have d : HasDerivAt (fun u : ℝ => x + u • V x) (V x) s := by
    simpa using ((hasDerivAt_id s).smul_const (V x)).const_add x
  have j : (fun u => R u x) =ᶠ[𝓝 s] fun u => x + u • V x := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (a.charts t ht).chart x
  exact j.deriv_eq.trans d.deriv

theorem jac (hs : s ∈ Ioo (-δ) δ) (o : IsOpen E) (hx : x ∈ E) :
    pathJac (s • V) 1 x = (1+s)^3 := by
  have e : ⇑(R s) =ᶠ[𝓝 x] fun y => (1+s) • y := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact a.applied hs (subset_closure hy)
  rw [← (a.charts s hs).jac,e.fderiv_eq]
  change (fderiv ℝ ((1+s) • (id : Space → Space)) x).det = _
  rw [((hasFDerivAt_id x).const_smul (1+s)).fderiv]
  change LinearMap.det ((1+s) • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [Space]

theorem regularity (s : ℝ) : ContDiff ℝ 2 (s • V) := a.smooth.const_smul s

theorem relative (hs : s ∈ Ioo (-δ) δ) : Relative.Small W (R s) :=
  ⟨s • V,a.charts _ hs,a.regularity s,fun x =>
    ⟨(a.size s x).1.trans (a.small _ hs),(a.size s x).2.trans (a.small _ hs)⟩,
    scaled_support a.supported s⟩

theorem wall (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (s : ℝ) :
    ∃ f g, WallMotion i o Ψ W f g (s • V) (s • V) (s • V) := by
  have c := (a.regularity s).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  exact ⟨fun x => ⟪(s • V) (movedPoint Ψ i x),movedNormal Ψ i x⟫,
    fun x => ⟪(s • V) (movedPoint Ψ o x),movedNormal Ψ o x⟫,
    c,c,c,scaled_support a.supported s,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Ray

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
