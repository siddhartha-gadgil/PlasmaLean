/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDynamics

/-! # Accumulated mass and material acceleration along the particle flow -/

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

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

variable {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

theorem equal_of_stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℝ → E} (k : Convex ℝ I) (ht : t ∈ I) (h0 : 0 ∈ I)
    (a : ∀ s ∈ I, HasDerivAt z 0 s) : z t = z 0 := by
  have m := k.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (fun s hs => (a s hs).hasDerivWithinAt) (fun _ _ => (norm_zero (E:=E)).le) h0 ht
  simpa [sub_eq_zero] using m

namespace System

variable (s : System Ω I B μ p ρ γ N U G) (h : Patch Ω K P I) (f : Follows Ω I P U)
    (ht : t ∈ I) (hx : x ∈ Ω)
include s h f ht hx

theorem density_path :
    HasDerivAt (fun r => J P r x * N r (P r x)) 0 t := by
  have d := f.path_rate h ht hx (s.dn t ht _ (h.mem ht hx))
  rw [s.mass t ht _ (h.mem ht hx)] at d
  have r := (f.jac_rate h ht hx).mul d
  rw [show J P t x * fieldDiv (U t) (P t x) * N t (P t x) +
      J P t x * (-N t (P t x) * fieldDiv (U t) (P t x)) = 0 by ring] at r
  exact r

theorem density_eq (k : Convex ℝ I) (h0 : 0 ∈ I) : N t x = density (P t) x := by
  let y := (P t).symm x
  have m : y ∈ Ω := h.mem_symm ht hx
  have z := equal_of_stationary (z:=fun r => J P r y * N r (P r y)) k ht h0
    (fun r hr => s.density_path h f hr m)
  have q : J P 0 y = 1 := by simp [J,F,h.start,Homeomorph.refl,ContinuousLinearMap.det]
  rw [q,one_mul,h.start,Homeomorph.refl_apply,id_eq,(s.initial _ m).1,
    show P t y = x from (P t).apply_symm_apply _] at z
  exact (inv_eq_of_mul_eq_one_right z).symm

theorem acceleration_eq (d : UniqueDiffWithinAt ℝ I t) :
    advect U U t x = spatialAcceleration P t x := by
  let y := (P t).symm x
  have m : y ∈ Ω := h.mem_symm ht hx
  have r := f.path_rate h ht m (s.du t ht _ (h.mem ht m))
  have b : HasDerivWithinAt (fun z => Material.velocity P z y)
      (advect U U t (P t y)) I t :=
    r.hasDerivWithinAt.congr (fun z hz => f z hz y m) (f t ht y m)
  rw [show P t y = x from (P t).apply_symm_apply _] at b
  exact (b.derivWithin d).symm.trans
    ((rate_velocity h.regular t y).hasDerivWithinAt.derivWithin d)

theorem gradient_rate : Fdot P t x = (fderiv ℝ (U t) (P t x)).comp (F P t x) := by
  have c : DifferentiableAt ℝ (U t) (P t x) :=
    (s.du t ht _ (h.mem ht hx)).comp _
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  have p : ContDiff ℝ 2 (P t) := h.regular.comp (contDiff_const.prodMk contDiff_id)
  have e : Material.velocity P t =ᶠ[𝓝 x] U t ∘ P t := by
    filter_upwards [h.op.mem_nhds hx] with y hy using f t ht y hy
  rw [Fdot_eq h.regular,e.fderiv_eq,fderiv_comp _ c (p.differentiable (by norm_num) x)]
  rfl

end System

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
