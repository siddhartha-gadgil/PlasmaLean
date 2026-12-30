/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGauge

/-! # The missing derivative of a C¹ field occurs only in a gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

open WallPath

/-- The C¹ part of the magnetic variation, involving no derivative of B. -/
def deformation (V B : Space → Space) := transport V B + transpose V B

theorem deformation_smooth (a : ContDiff ℝ 2 V) (b : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (deformation V B) := by
  have h : ContDiff ℝ 1 (fderiv ℝ V) := a.fderiv_right (by norm_num)
  exact ((h.clm_apply b).sub ((WallPath.div_smooth a).smul b)).add (transpose_smooth a b)

/-- The compensating potential is the scalar product with the displacement. -/
theorem deformation_eq {x : Space} (a : DifferentiableAt ℝ V x)
    (b : DifferentiableAt ℝ B x) (c : fieldCurl B x = 0) (d : fieldDiv B x = 0) :
    deformation V B x - _root_.gradient (fun y => ⟪B y,V y⟫) x = frozen V B x := by
  have h : _root_.gradient (fun y => ⟪B y,V y⟫) x =
      transpose V B x + fderiv ℝ B x (V x) := by
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left,fderiv_inner_apply ℝ b a,inner_add_left,transpose,
      ContinuousLinearMap.adjoint_inner_left,inner_apply_symm_of_curlOp_eq_zero c]
  rw [deformation,Pi.add_apply,transport_eq a b d,h]
  abel

/-- The standing assumptions on the background suffice. Cut it off only
after extending to an open neighbourhood of the closure. -/
theorem Gauge.exists_of_motion (s : WallPath.Side D B) (c : ContDiff ℝ 2 V)
    (a : (Q : Space → Space) =ᵐ[volume.restrict D] frozen V B)
    (k : (d : Space → ℝ) =ᵐ[volume.restrict D] fieldDiv V) :
    Nonempty (Gauge Q d) := by
  obtain ⟨Ω,o,u,h⟩ := s.ext
  obtain ⟨Z,b,t,e⟩ := cut_regular s.cp o u (by norm_num) h
  refine ⟨deformation V Z,fun y => ⟪Z y,V y⟫,fieldDiv V,deformation_smooth c b,
    b.inner ℝ (c.of_le (by norm_num)),?_,WallPath.div_smooth c,?_,k⟩
  · exact t.mono fun y m n => m (by simp [show Z y = 0 from n])
  filter_upwards [ae_restrict_mem s.md,a] with x hx ax
  have l := e x (subset_closure hx)
  have cx : fieldCurl Z x = 0 := by rw [fieldCurl,l.fderiv_eq]; exact s.curl x hx
  have dx : fieldDiv Z x = 0 := by rw [fieldDiv,l.fderiv_eq]; exact s.div x hx
  have fr : (fun y => cross (V y) (Z y)) =ᶠ[𝓝 x] fun y => cross (V y) (B y) := by
    filter_upwards [l] with y hy
    rw [hy]
  rw [ax,Pi.sub_apply,deformation_eq (c.differentiable (by norm_num) x)
    (b.differentiable one_ne_zero x) cx dx,frozen,frozen,fieldCurl,fieldCurl,fr.fderiv_eq]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
