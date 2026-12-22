/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPinnedControl
public import PlasmaLean.Design.CircularMovingCenterTrace

/-! # Uniform analytic continuation of the reversed central label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PhaseData Stress

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open CoilControl

open RotationSeries

open PlasmaLean.Circular.Construction.Flow.Cauchy



theorem reverse_control {A g : Label} {s : ℝ} (ps : 0 < s) (inv : InverseControl A s)
    (right : ∀ q : Plane, A (g q,q.2) = q.1) (θ α : ℝ)
    (deg : ∀ u : ℝ, -g (-(u+2*π)+θ,0)-α = -g (-u+θ,0)-α+2*π) :
    ∃ l : ℂ → ℂ, (∀ u : ℝ, l u = ((-g (-u+θ,0)-α : ℝ):ℂ)) ∧
      (∀ z, l (z+2*π) = l z+2*π) ∧
      ∀ z : ℂ, |z.im| < s → AnalyticAt ℂ l z ∧ ‖deriv l z‖ ≤ 2 ∧ |(l z).im| ≤ 2*|z.im| := by
  obtain ⟨X,ax,rx,left,_,bd⟩ := inv
  let v : ℂ → Angles := fun z => (-z+θ,0)
  let m : ℂ → ℂ := fun z => -X (v z)-α
  have re (u : ℝ) : m u = ((-g (-u+θ,0)-α : ℝ):ℂ) := by
    have e := left (g (-u+θ,0),0)
    rw [right (-u+θ,0)] at e
    have eq : X (((-u+θ:ℝ):ℂ),0) = (g (-u+θ,0):ℂ) := by
      apply Complex.ext
      · simpa [Newton.slice] using e
      · simpa using rx (-u+θ) 0
    unfold m v
    push_cast at eq ⊢
    rw [eq]
  have ana (z : ℂ) (hz : |z.im| < s) : AnalyticAt ℂ m z ∧ ‖deriv m z‖ ≤ 2 := by
    have mem : v z ∈ Newton.strip s := by simp [v,Newton.strip,hz,ps]
    have av : AnalyticAt ℂ v z := (analyticAt_id.neg.add analyticAt_const).prod analyticAt_const
    refine ⟨(ax _ mem |>.comp av).neg.sub analyticAt_const,?_⟩
    have dv : HasDerivAt v ((-1,0):Angles) z :=
      ((hasDerivAt_id' z).neg.add_const _).prodMk (hasDerivAt_const _ _)
    have dm := (((ax _ mem).differentiableAt.hasFDerivAt.comp_hasDerivAt z dv).neg.sub_const (α:ℂ))
    rw [show deriv m z = _ from dm.deriv,norm_neg]
    exact ((fderiv ℂ X (v z)).le_opNorm _).trans (by simpa [Prod.norm_def] using (bd _ mem).2)
  let l := fun z : ℂ => if |z.im| < s then m z else z
  refine ⟨l,fun u => by simp [l,ps,re],?_,?_⟩
  · intro z
    by_cases hz : |z.im| < s
    · simp only [l,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.im_ofNat,
        mul_zero,zero_mul,add_zero,ite_eq_left hz]
      apply line_identity (f := fun z => m (z+2*π)) (g := fun z => m z+2*π) _ _ _ hz
      · intro w hw
        exact (ana _ (by simpa using hw : |(w+2*π).im| < s)).1.differentiableAt.comp w
          (differentiableAt_id.add_const _)
      · exact fun w hw => (ana w hw).1.differentiableAt.add_const _
      · intro u
        rw [← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_mul,← Complex.ofReal_add,re,re,deg]
        push_cast
        rfl
    · simp [l,hz]
  intro z hz
  have same : l =ᶠ[𝓝 z] m := by
    filter_upwards [Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds hz)] with u hu
    exact ite_eq_left hu
  refine ⟨(ana z hz).1.congr same.symm,by rw [same.deriv_eq]; exact (ana z hz).2,?_⟩
  have cv : Convex ℝ {t : ℂ | |t.im| < s} := by
    rw [show {t : ℂ | |t.im| < s} = Complex.imCLM ⁻¹' Ioo (-s) s by
      ext t; exact abs_lt (a := t.im) (b := s)]
    exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have e := cv.norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (ana u hu).1.differentiableAt) (fun u hu => (ana u hu).2)
    (show (z.re:ℂ) ∈ {t : ℂ | |t.im| < s} by simpa using ps) hz
  have le := (Complex.abs_im_le_norm _).trans e
  rw [same.eq_of_nhds]
  rw [show z - (z.re:ℂ) = (z.im:ℂ)*Complex.I by apply Complex.ext <;> simp] at le
  simpa [re] using le

end Persist
end PlasmaLean.Circular.Construction.Flow
