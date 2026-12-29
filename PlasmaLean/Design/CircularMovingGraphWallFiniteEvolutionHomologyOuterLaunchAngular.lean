/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchClock

/-! # Wall-preserving angular charts in physical coordinates -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


theorem SmoothClock.of_path (c : ContDiff ℝ 14 (fun z : ℝ × Space => R z.1 z.2))
    (z : R 0 = Homeomorph.refl _) (w : ∀ t, ContDiff ℝ 2 (R t).symm)
    (f : ∀ t, EqOn (R t) id Wᶜ) : SmoothClock W R := by
  have r : Regular R := c.of_le (by norm_num)
  have d (t : ℝ) : ContDiff ℝ 2 (R t) := r.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨z,c,fun t => ?_⟩
  have j (x) : (fderiv ℝ (R t) x).det = pathJac (displacement R t) 1 x := by
    rw [pathJac,one_smul,show displacement R t = ⇑(R t) - id from rfl,
      fderiv_sub ((d t).differentiable (by norm_num) x) differentiableAt_id,fderiv_id,
      add_sub_cancel]
  refine ⟨displacement R t,fun x => (add_sub_cancel x (R t x)).symm,d t,w t,j,?_,f t,?_⟩
  · intro x
    rw [← j]
    have s : Continuous (fun t => Material.J R t x) :=
      (smooth_J r).continuous.comp (continuous_id.prodMk continuous_const)
    by_contra! n
    obtain ⟨a,y⟩ := intermediate_value_univ t 0 s
      (show (0:ℝ) ∈ Icc (Material.J R t x) (Material.J R 0 x)
        from ⟨n,(first_J z x).ge.trans' zero_le_one⟩)
    have h := fderiv_comp x ((w a).differentiable (by norm_num) (R a x))
      ((d a).differentiable (by norm_num) x)
    rw [(R a).symm_comp_self,fderiv_id] at h
    have e : ((fderiv ℝ (R a).symm (R a x)).comp (fderiv ℝ (R a) x)).det =
        (fderiv ℝ (R a).symm (R a x)).det * Material.J R a x := LinearMap.det_comp _ _
    rw [← h,show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id,
      show Material.J R a x = 0 from y,mul_zero] at e
    exact one_ne_zero e
  exact compl_injective (by rw [← image_compl_eq (R t).bijective,(f t).image_eq,image_id])

structure Angular (Ψ : Space ≃ₜ Space) (o : CurvedFace) (E W : Set Space) (e : Plane)
    (R : ℝ → Space ≃ₜ Space) : Prop extends SmoothClock W R where
  stable : ∀ a, R a '' E = E
  labels : ∀ a z, (R a).symm (movedPoint Ψ o z) = movedPoint Ψ o (z + a • e)

include u in
theorem angular (e : Plane) :
    ∃ R, Angular Ψ o (core v.S v.w) W e R := by
  have a : Disjoint Wᶜ (range o.toTestFace.map) := by
    rw [Faces.face u.ref.oo]
    exact disjoint_left.mpr (fun _ hx k => hx (u.wall.gap (frontier_subset_closure k)))
  obtain ⟨P,h,f⟩ := o.angular_translation (-e) u.wall.op.isClosed_compl a
  let R := fun t => Ψ.symm.trans ((P.homeomorph t).trans Ψ)
  have c : ContDiff ℝ 14 (fun z : ℝ × Space => R z.1 z.2) :=
    (u.reg.smooth.of_le (by norm_num)).comp
      ((P.smooth.of_le (by norm_num)).comp
        (contDiff_fst.prodMk ((u.reg.backward.of_le (by norm_num)).comp contDiff_snd)))
  have w (t) : (R t).symm = R (-t) := by ext1 x; rfl
  refine ⟨R,⟨SmoothClock.of_path c ?_ ?_ ?_,?_,?_⟩⟩
  · ext1 x
    change Ψ (P.move 0 (Ψ.symm x)) = x
    rw [P.zero,Ψ.apply_symm_apply]
  · intro t
    rw [w]
    exact (c.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  · intro t x hx
    have i : Ψ.symm x = x := Ψ.symm_apply_eq.mpr (u.fix hx).symm
    change Ψ (P.move t (Ψ.symm x)) = x
    rw [i,f t _ hx]
    exact u.fix hx
  · intro t
    have l : P.Translates o (-e) := h
    change (Ψ ∘ P.move t ∘ Ψ.symm) '' _ = _
    have n : Ψ.symm '' (Ψ '' core o.R o.z) = core o.R o.z := by
      rw [← image_comp,Ψ.symm_comp_self,image_id]
    rw [← u.outer,image_comp,image_comp,n,l.core_image]
  intro t z
  change Ψ (P.move (-t) (Ψ.symm (Ψ (o.toTestFace.map z)))) = _
  rw [Ψ.symm_apply_apply,h,neg_smul,smul_neg,neg_neg]
  rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
