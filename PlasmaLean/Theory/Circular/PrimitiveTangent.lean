/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.ActionPulse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The return primitive determines the leading drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular
open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a κ : ℝ} {J : ℝ × E → ℝ} {F : ℝ × ℝ × E → E}
    {S : ℝ × ℝ × E → ℝ} {L : E → E →L[ℝ] ℝ}

/-- S is the scaled action along a return. L is a primitive on the
mirror section. κ accounts for the convention used for the one-pass action. -/
structure ReturnPrimitive (J : ℝ × E → ℝ) (a κ : ℝ) (F : ℝ × ℝ × E → E)
    (S : ℝ × ℝ × E → ℝ) (L : E → E →L[ℝ] ℝ) : Prop where
  scale : κ ≠ 0
  smooth : ContDiffAt ℝ 2 F (0,a,0)
  action : ContDiffAt ℝ 2 S (0,a,0)
  form : ContDiffAt ℝ 1 L 0
  base : ∀ᶠ x in 𝓝 (a,(0:E)), F (0,x) = x.2
  exactness : ∀ᶠ y in 𝓝 ((0:ℝ),a,(0:E)), ∀ v : E,
    fderiv ℝ S y (0,0,v) = L (F y) (fderiv ℝ F y (0,0,v)) - L y.2.2 v
  leading : ∀ᶠ x in 𝓝 (a,(0:E)),
    fderiv ℝ S (0,x) (1,0) = L x.2 (fderiv ℝ F (0,x) (1,0)) + κ*J x

private theorem variation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → W}
    {p : ℝ → V} {q : V} (h : ContDiffAt ℝ 2 G (p 0)) (d : HasDerivAt p q 0) (v : V) :
    HasDerivAt (fun t => fderiv ℝ G (p t) v) (fderiv ℝ (fderiv ℝ G) (p 0) q v) 0 := by
  have a : ContDiffAt ℝ 1 (fderiv ℝ G) (p 0) := h.fderiv_right (by norm_num)
  have dh := (a.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 d
  simpa only [Function.comp_def,map_zero,add_zero] using
    dh.clm_apply (hasDerivAt_const (0:ℝ) v)

theorem ReturnPrimitive.drift (h : ReturnPrimitive J a κ F S L)
    (cj : ContDiffAt ℝ 2 J (a,0)) :
    ∀ᶠ x in 𝓝 (a,(0:E)), ∀ v : E,
      let Y := fderiv ℝ F (0,x) (1,0)
      κ*fderiv ℝ (fun u => J (x.1,u)) x.2 v =
        fderiv ℝ L x.2 Y v - fderiv ℝ L x.2 v Y := by
  have ts : Tendsto (fun x : ℝ × E => ((0:ℝ),x)) (𝓝 (a,0)) (𝓝 (0,a,0)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ts.eventually (h.smooth.eventually (by norm_num)),
    ts.eventually (h.action.eventually (by norm_num)),
    ts.eventually (eventually_eventually_nhds.mpr h.exactness),
    eventually_eventually_nhds.mpr h.base, eventually_eventually_nhds.mpr h.leading,
    cj.eventually (by norm_num), (continuous_snd.tendsto (a,(0:E))).eventually
      (h.form.eventually (by norm_num))] with x cf cs ex base lead j cl v
  let Y := fderiv ℝ F (0,x) (1,0)
  have e : F (0,x) = x.2 := base.self_of_nhds
  let p := fun t : ℝ => (t,x)
  let u := fun t : ℝ => x.2+t • v
  let q := fun t : ℝ => ((0:ℝ),x.1,u t)
  have eq : q 0 = (0,x) := by simp [q,u]
  have dp : HasDerivAt p ((1:ℝ),(0:ℝ × E)) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have du : HasDerivAt u v 0 := by simpa [u] using
    ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x.2
  have dq : HasDerivAt q ((0:ℝ),(0:ℝ),v) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk du)
  have t : Tendsto (fun t => (x.1,u t)) (𝓝 0) (𝓝 x) := by
    simpa [u] using (continuousAt_const (y := x.1)).prodMk_nhds du.continuousAt
  have f := (cf.differentiableAt (by norm_num)).hasFDerivAt
  have qf : ContDiffAt ℝ 2 F (q 0) := eq.symm ▸ cf
  have qs : ContDiffAt ℝ 2 S (q 0) := eq.symm ▸ cs
  have first := (qf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 dq
  have lin := first.unique (du.congr_of_eventuallyEq (t.eventually base))
  rw [eq] at lin
  have l := (cl.differentiableAt one_ne_zero).hasFDerivAt
  have lp : HasDerivAt (L ∘ F ∘ p) (fderiv ℝ L x.2 Y) 0 := by
    have d := f.comp_hasDerivAt 0 dp
    exact (show HasFDerivAt L (fderiv ℝ L x.2) ((F ∘ p) 0) by
      change HasFDerivAt _ _ (F (0,x)); rw [e]; exact l).comp_hasDerivAt 0 d
  have one := (variation cs dp (0,0,v)).unique
    (((lp.clm_apply (variation cf dp (0,0,v))).sub_const (L x.2 v)).congr_of_eventuallyEq
      ((dp.continuousAt.tendsto.eventually ex).mono fun _ b => b v))
  have lu : HasDerivAt (L ∘ u) (fderiv ℝ L x.2 v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt _ _ du
    simpa [u] using l
  have ju : DifferentiableAt ℝ (fun y => J (x.1,y)) (u 0) := by
    simp only [u,zero_smul,add_zero]
    exact (j.differentiableAt (by norm_num)).comp x.2 (f := fun y => (x.1,y)) (by fun_prop)
  have two := (variation qs dq (1,0)).unique
    (((lu.clm_apply (variation qf dq (1,0))).add
      ((ju.hasFDerivAt.comp_hasDerivAt 0 du).const_mul κ)).congr_of_eventuallyEq
        (t.eventually lead))
  simp only [Function.comp_apply,p,e,lin] at one
  simp only [Function.comp_apply,eq,u,zero_smul,add_zero] at two
  rw [(cs.isSymmSndFDerivAt (by simp)).eq (0,0,v) (1,0),
      (cf.isSymmSndFDerivAt (by simp)).eq (0,0,v) (1,0)] at two
  dsimp [Y] at *
  linarith

theorem ReturnPrimitive.tangent (h : ReturnPrimitive J a κ F S L)
    (cj : ContDiffAt ℝ 2 J (a,0)) : TangentReturn J a F := by
  refine ⟨h.smooth,h.base,?_⟩
  filter_upwards [h.drift cj] with x hx
  exact (mul_eq_zero.mp ((hx _).trans (sub_self _))).resolve_left h.scale

end PlasmaLean.Circular
