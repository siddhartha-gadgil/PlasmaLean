/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDecay
public import PlasmaLean.Design.CircularStackReciprocalPair
public import PlasmaLean.Design.CircularMovingNewton

/-! # Green identity for a regularized Newtonian pole -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

structure Potential (D : Set Space) where
  u : Space → ℝ
  Y : Space → Space
  cu : ContDiff ℝ 1 u
  cy : ContDiff ℝ 1 Y
  decay : Tendsto u (cocompact Space) (𝓝 0)
  grad : ∀ x ∈ D, ∀ v, fderiv ℝ u x v = inner ℝ (Y x) v

def HarmonicSide.potential {D : Set Space} (a : HarmonicSide D) : Potential D :=
  ⟨a.u,a.Y,a.cu,a.cy,a.decay,a.grad⟩

namespace Potential

variable {D : Set Space} (a b : Potential D)

def pairFlux (x : Space) := a.u x • b.Y x - b.u x • a.Y x

def scale (x : Space) := a.u x ^ 2 + b.u x ^ 2

theorem pair_reg : ContDiff ℝ 1 (a.pairFlux b) :=
  (a.cu.smul b.cy).sub (b.cu.smul a.cy)

theorem pair_div (x : Space) (hx : x ∈ D) : fieldDiv (a.pairFlux b) x = a.u x * fieldDiv b.Y x - b.u x * fieldDiv a.Y x := by
  have e (u v : Potential D) :
      fieldDiv (fun y => u.u y • v.Y y) x = inner ℝ (u.Y x) (v.Y x) + u.u x * fieldDiv v.Y x := by
    rw [fieldDiv_smul (u.cu.differentiable one_ne_zero x)
      (v.cy.differentiable one_ne_zero x),QSRank.along,u.grad x hx]
  have d (u v : Potential D) : DifferentiableAt ℝ (fun y => u.u y • v.Y y) x :=
    (u.cu.smul v.cy).differentiable one_ne_zero x
  change fieldDiv ((fun y => a.u y • b.Y y) - fun y => b.u y • a.Y y) x = _
  rw [fieldDiv,fderiv_sub (d a b) (d b a),divOp_sub]
  change fieldDiv (fun y => a.u y • b.Y y) x - fieldDiv (fun y => b.u y • a.Y y) x = _
  rw [e,e,real_inner_comm]
  ring

theorem scale_pos (x : Space) (h : a.pairFlux b x ≠ 0) : 0 < a.scale b x := by
  by_cases hu : a.u x = 0
  · have hv : b.u x ≠ 0 := fun hv => h (by simp [pairFlux,hu,hv])
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)

theorem scale_estimate (x : Space) (hx : x ∈ D) :
    ‖fderiv ℝ (a.scale b) x (a.pairFlux b x)‖ ≤
      a.scale b x * (2*(‖a.Y x‖^2 + ‖b.Y x‖^2)) := by
  let v := a.pairFlux b x
  have h := ((a.cu.differentiable one_ne_zero x).hasFDerivAt.pow 2).add
    ((b.cu.differentiable one_ne_zero x).hasFDerivAt.pow 2)
  have e : fderiv ℝ (a.scale b) x v =
      2*a.u x*inner ℝ (a.Y x) v + 2*b.u x*inner ℝ (b.Y x) v := by
    have eq : fderiv ℝ (a.scale b) x = _ := h.fderiv
    rw [eq]
    simp [smul_apply,a.grad x hx,b.grad x hx,two_mul]
  have nv : ‖v‖ ≤ |a.u x| * ‖b.Y x‖ + |b.u x| * ‖a.Y x‖ := by
    simpa [v,pairFlux,norm_smul] using norm_sub_le (a.u x • b.Y x) (b.u x • a.Y x)
  have est (u : Potential D) :
      ‖2*u.u x*inner ℝ (u.Y x) v‖ ≤ 2*|u.u x| *(‖u.Y x‖*‖v‖) := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
  change ‖fderiv ℝ (a.scale b) x v‖ ≤ _
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (est a) (est b)).trans ?_)
  calc
    _ = 2 * (|a.u x| *‖a.Y x‖ + |b.u x| *‖b.Y x‖) * ‖v‖ := by ring
    _ ≤ 2 * (|a.u x| *‖a.Y x‖ + |b.u x| *‖b.Y x‖) *
        (|a.u x| * ‖b.Y x‖ + |b.u x| * ‖a.Y x‖) := by gcongr
    _ ≤ _ := by
      have alg (u w c d : ℝ) :
          2*(u*c+w*d)*(u*d+w*c) ≤ (u^2+w^2)*(2*(c^2+d^2)) := by
        nlinarith [sq_nonneg (u*d-w*c),sq_nonneg (u*c-w*d),sq_nonneg ((u*c+w*d)-(u*d+w*c))]
      simpa [scale,sq_abs] using alg |a.u x| |b.u x| ‖a.Y x‖ ‖b.Y x‖

end Potential

theorem source_identity (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a b : Potential (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    (mb : MemLp b.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    (pos : ∀ x, 0 < b.u x) (ig : IntegrableOn (fieldDiv (a.pairFlux b)) (core i.R i.z)ᶜ) :
    cell ((a.u ∘ i.toTestFace.map) * flux i b.Y) -
    cell ((b.u ∘ i.toTestFace.map) * flux i a.Y) = ∫ x in (core i.R i.z)ᶜ, fieldDiv (a.pairFlux b) x := by
  have cs : ContDiff ℝ 1 (a.scale b) := (a.cu.pow 2).add (b.cu.pow 2)
  have dec : Tendsto (a.scale b) (cocompact Space) (𝓝 0) := by
    unfold Potential.scale
    simpa using (a.decay.pow 2).add (b.decay.pow 2)
  have im : IntegrableOn (fun x => 2*(‖a.Y x‖^2 + ‖b.Y x‖^2)) (core i.R i.z)ᶜ := by
    have h := ((ma.norm.integrable_mul ma.norm).add (mb.norm.integrable_mul mb.norm)).const_mul
      (2:ℝ)
    simpa [IntegrableOn,pow_two,Pi.mul_def] using h
  have e := decay_source i out axis cp (a.pair_reg b) ig cs dec
    (fun x => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (pos x))) (fun x => by positivity) im (a.scale_estimate b)
  have c (u v : Potential (core i.R i.z)ᶜ) :
      Continuous ((u.u ∘ i.toTestFace.map) * flux i v.Y) :=
    (u.cu.continuous.comp i.ak.continuous).mul (flux_cont i v.cy.continuous)
  rw [cell_eq (c a b),cell_eq (c b a),
    ← integral_sub (cell_integrable (c a b)) (cell_integrable (c b a)),← e]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Pi.mul_apply,Function.comp_apply,Potential.pairFlux,
    inner_sub_left,real_inner_smul_left]
  ring

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
