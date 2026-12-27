/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphKilledMoment
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Nullity of interior grazing contacts for kinetic trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set Filter MeasureTheory Fields
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [ν.IsAddHaarMeasure]

/-- A parametrized hypersurface is null. Pad the parameter with a zero coordinate
and use the equal-dimensional null image lemma on that hyperplane. -/
theorem null_sheet {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (dim : Module.finrank ℝ X = Module.finrank ℝ Y + 1)
    (ac : μ ≪ ν) {s : Set Y} {f : Y → X} (df : DifferentiableOn ℝ f s) :
    μ (f '' s) = 0 := by
  let e : X ≃L[ℝ] (Y × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod,Module.finrank_self,dim])
  let K := LinearMap.ker ((LinearMap.snd ℝ Y ℝ).comp e.toLinearEquiv.toLinearMap)
  have strict : K ≠ ⊤ := by
    intro h
    have mem : e.symm (0,1) ∈ K := h.symm ▸ Submodule.mem_top
    have z : (e (e.symm (0,1))).2 = 0 := mem
    simp at z
  let p : X → Y := fun x => (e x).1
  have dp : Differentiable ℝ p := e.differentiable.fst
  have nul : ν (p ⁻¹' s ∩ (K : Set X)) = 0 :=
    measure_mono_null inter_subset_right (Measure.addHaar_submodule ν K strict)
  apply ac
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero ν
    (df.comp (dp.differentiableOn (s := p ⁻¹' s ∩ (K : Set X))) (fun _ hx => hx.1)) nul)
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨e.symm (y,0),⟨?_,?_⟩,?_⟩
  · change p _ ∈ s
    simpa [p] using hy
  · change (e (e.symm (y,0))).2 = 0
    simp
  · simp [Function.comp,p]

/-- The wall admits a smooth parametrization of its tangent bundle.
Only a local defining function on the inner side is needed. -/
structure GrazingWall (U : Set Space) where
  wall : ℝ × ℝ → Space
  tangent : (ℝ × ℝ) × (ℝ × ℝ) → Space
  dw : Differentiable ℝ wall
  dt : Differentiable ℝ tangent
  chart : ∀ y ∈ frontier U, ∃ (q : ℝ × ℝ) (g : Space → ℝ),
    wall q = y ∧ DifferentiableAt ℝ g y ∧ g y = 0 ∧
    (∀ᶠ x in 𝓝 y, x ∈ closure U → 0 ≤ g x) ∧
    ∀ v : Space, fderiv ℝ g y v = 0 → ∃ a, tangent (q,a) = v

/-- Each interior contact of a confined trajectory is tangential. Pulling
all such contacts back by the phase flow gives a five-dimensional image. -/
theorem regular_ae {U : Set Space} {h : ℝ} (op : IsOpen U) (w : GrazingWall U)
    (dim : Module.finrank ℝ X = 6) (ac : μ ≪ ν)
    {p v : X → ℝ → Space} (init : ∀ᵐ x ∂μ, p x 0 ∈ U)
    (dx : ∀ x t, t ∈ Ioo 0 h → HasDerivAt (p x) (v x t) t)
    (back : ℝ × Space × Space → X)
    (db : DifferentiableOn ℝ back (Ioo 0 h ×ˢ univ))
    (inv : ∀ x t, t ∈ Ioo 0 h → back (t,p x t,v x t) = x) :
    ∀ᵐ x ∂μ, RegularPath U h (p x) := by
  let F : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ × Space × Space :=
    fun z => (z.1,w.wall z.2.1,w.tangent z.2)
  have d : Differentiable ℝ F :=
    differentiable_fst.prodMk ((w.dw.comp differentiable_snd.fst).prodMk
      (w.dt.comp differentiable_snd))
  have nul : μ ((back ∘ F) '' (Ioo 0 h ×ˢ univ)) = 0 :=
    null_sheet (by simp [dim,Module.finrank_prod]) ac
      (db.comp d.differentiableOn (fun _ hz => ⟨hz.1,mem_univ _⟩))
  have good : ∀ᵐ x ∂μ, x ∉ (back ∘ F) '' (Ioo 0 h ×ˢ univ) := by
    rw [ae_iff]; simpa only [not_not,ofPred_mem_eq] using nul
  filter_upwards [init,good] with x start avoid
  by_contra bad
  unfold RegularPath at bad
  push Not at bad
  obtain ⟨⟨t,ht,out⟩,cl,fin⟩ := bad
  have fr : p x t ∈ frontier U := by rw [op.frontier_eq]; exact ⟨cl t ht,out⟩
  have it : t ∈ Ioo 0 h := ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact out start),
    lt_of_le_of_ne ht.2 (by rintro rfl; exact fin fr)⟩
  obtain ⟨q,g,eq,dg,zero,side,span⟩ := w.chart _ fr
  have dv := dx x t it
  have m : IsLocalMin (g ∘ p x) t := by
    filter_upwards [Ioo_mem_nhds it.1 it.2,dv.continuousAt.eventually side] with s hs gs
    exact zero.le.trans (gs (cl s (Ioo_subset_Icc_self hs)))
  obtain ⟨a,ha⟩ := span _ (m.hasDerivAt_eq_zero (dg.hasFDerivAt.comp_hasDerivAt t dv))
  apply avoid
  exact ⟨(t,q,a),⟨it,mem_univ _⟩,by simp [F,eq,ha,inv x t it]⟩

/-- For a twice differentiable wall, its two angular derivatives give the
required velocity chart whenever they span the tangent plane. -/
def GrazingWall.ofParam {U : Set Space} (K : ℝ × ℝ → Space)
    (smooth : ContDiff ℝ 2 K)
    (wall : ∀ y ∈ frontier U, ∃ (q : ℝ × ℝ) (g : Space → ℝ),
      K q = y ∧ DifferentiableAt ℝ g y ∧ g y = 0 ∧
      (∀ᶠ x in 𝓝 y, x ∈ closure U → 0 ≤ g x) ∧
      ∀ v : Space, fderiv ℝ g y v = 0 → ∃ a, fderiv ℝ K q a = v) :
    GrazingWall U where
  wall := K
  tangent z := fderiv ℝ K z.1 z.2
  dw := smooth.differentiable (by norm_num)
  dt := (((smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).comp
    differentiable_fst).clm_apply differentiable_snd
  chart := wall

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
