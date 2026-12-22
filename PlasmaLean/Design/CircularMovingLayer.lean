/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilFilaments
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # From a pointwise layer formula to equality of finite jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Fields Set Filter Topology MeasureTheory
open scoped ContDiff

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
  {K J : Set Space} [CompactSpace ↥K] [CompactSpace ↥J] {n : ℕ}
  {f : Z → Space → Space} {H : Space → Space}

abbrev jetContinuousENorm (E : Type) [NormedAddCommGroup E] : ContinuousENorm E := inferInstance

local instance : ContinuousENorm (Jet K n) := jetContinuousENorm (Jet K n)

private theorem restrict_integral {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {g : Z → E} (ig : Integrable g ν) : Integrable (fun z => L (g z)) ν :=
  L.integrable_comp ig

private theorem map_layer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) {g : Z → E} (ig : Integrable g ν) :
    L (∫ z, g z ∂ν) = ∫ z, L (g z) ∂ν := (L.integral_comp_comm ig).symm

private theorem layer_taylor
    (smooth : ∀ z, ∀ x ∈ J, ContDiffAt ℝ ∞ (f z) x)
    (integ : Integrable (fun z => jet J n (f z)) ν)
    (eq : EqOn H (fun x => ∫ z, f z x ∂ν) (interior J)) :
    HasFTaylorSeriesUpToOn (n : ℕ∞ω) H
      (fun x i => ∫ z, ftaylorSeries ℝ (f z) x i ∂ν) (interior J) := by
  have ev (x : ↥J) (i : Fin (n+1)) :
      Integrable (fun z => ftaylorSeries ℝ (f z) x i.val) ν := by
    let L : Jet J n →L[ℝ] (Space [×i.val]→L[ℝ] Space) :=
      (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.proj i)
    exact (restrict_integral (E := Jet J n) (F := (Space [×i.val]→L[ℝ] Space)) L integ).congr (Eventually.of_forall fun z => jet_apply (smooth z) i x)
  refine HasFTaylorSeriesUpToOn.congr ?_ eq
  apply hasFTaylorSeriesUpToOn_integral_of_le_bound (F := fun x z => f z x)
    (p := fun x z => ftaylorSeries ℝ (f z) x) (bound := fun _ z => ‖jet J n (f z)‖) isOpen_interior
  · intro x hx m hm
    have le : m ≤ n := by exact_mod_cast hm
    exact (ev ⟨x,interior_subset hx⟩ ⟨m,by omega⟩).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z x hx m hm
    have le : m ≤ n := by exact_mod_cast hm
    let i : Fin (n+1) := ⟨m,by omega⟩
    let y : ↥J := ⟨x,interior_subset hx⟩
    have e := ((jet J n (f z) i).norm_coe_le_norm y).trans (norm_le_pi_norm (jet J n (f z)) i)
    rw [jet_apply (smooth z)] at e
    exact e
  · exact fun _ _ => integ.norm
  · apply Eventually.of_forall
    intro z
    have cd : ContDiffOn ℝ (n : ℕ∞ω) (f z) (interior J) :=
      fun x hx => ((smooth z x (interior_subset hx)).of_le (by simp)).contDiffWithinAt
    exact (cd.ftaylorSeriesWithin isOpen_interior.uniqueDiffOn).congr_series
      (fun i _ => iteratedFDerivWithin_of_isOpen i isOpen_interior)

theorem layer_smooth
    (smooth : ∀ z, ∀ x ∈ J, ContDiffAt ℝ ∞ (f z) x)
    (integ : ∀ m, Integrable (fun z => jet J m (f z)) ν)
    (eq : EqOn H (fun x => ∫ z, f z x ∂ν) (interior J)) :
    ∀ x ∈ interior J, ContDiffAt ℝ ∞ H x := by
  intro x hx
  apply contDiffAt_infty.mpr
  intro m
  have ts := layer_taylor smooth (integ m) eq
  have ts' : HasFTaylorSeriesUpToOn ((m : ℕ∞) : ℕ∞ω) H
      (fun x i => ∫ z, ftaylorSeries ℝ (f z) x i ∂ν) (interior J) := by simpa using ts
  simpa using ts'.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)

/-- Integrability on the larger observation set supplies the majorants for
all spatial derivatives, including those at the boundary of K. -/
theorem layer_jet (sub : K ⊆ interior J)
    (smooth : ∀ z, ∀ x ∈ J, ContDiffAt ℝ ∞ (f z) x)
    (integ : Integrable (fun z => jet J n (f z)) ν)
    (eq : EqOn H (fun x => ∫ z, f z x ∂ν) (interior J)) :
    Integrable (fun z => jet K n (f z)) ν ∧
    jet K n H = ∫ z, jet K n (f z) ∂ν := by
  have incl := sub.trans interior_subset
  let ι : C(↥K,↥J) := ⟨fun x => ⟨x,incl x.property⟩,by fun_prop⟩
  let L : Jet J n →L[ℝ] Jet K n := ContinuousLinearMap.pi fun i =>
    (ContinuousMap.compCLM ℝ (Space [×i.val]→L[ℝ] Space) ι).comp (ContinuousLinearMap.proj i)
  have sk (z) : ∀ y ∈ K, ContDiffAt ℝ ∞ (f z) y := fun y hy => smooth z y (incl hy)
  have ik : Integrable (fun z => jet K n (f z)) ν := by
    apply (restrict_integral (E := Jet J n) (F := Jet K n) L integ).congr
    apply Eventually.of_forall
    intro z
    funext i
    apply ContinuousMap.ext
    intro x
    change jet J n (f z) i (ι x) = jet K n (f z) i x
    rw [jet_apply (smooth z),jet_apply (sk z)]
    rfl
  refine ⟨ik,?_⟩
  have ts := layer_taylor smooth integ eq
  have ts' : HasFTaylorSeriesUpToOn ((n : ℕ∞) : ℕ∞ω) H
      (fun x i => ∫ z, ftaylorSeries ℝ (f z) x i ∂ν) (interior J) := by simpa using ts
  funext i
  have hi : (i.val : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have cd : ∀ y ∈ K, ContDiffAt ℝ (i.val : ℕ∞ω) H y := by
    intro y hy
    apply ContDiffAt.of_le (n := (n : ℕ∞ω)) _ hi
    simpa using ts'.contDiffOn.contDiffAt (isOpen_interior.mem_nhds (sub hy))
  apply ContinuousMap.ext
  intro x
  let ev : Jet K n →L[ℝ] (Space [×i.val]→L[ℝ] Space) :=
    (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.proj i)
  have e : jet K n H i x = iteratedFDeriv ℝ i.val H x := by
    unfold jet
    rw [dite_eq_left cd]
    rfl
  change jet K n H i x = ev (∫ z, jet K n (f z) ∂ν)
  erw [e,map_layer (E := Jet K n) (F := (Space [×i.val]→L[ℝ] Space)) ev ik,
    ← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := H) i.val isOpen_interior (sub x.property),
    ← ts.eq_iteratedFDerivWithin_of_uniqueDiffOn hi isOpen_interior.uniqueDiffOn (sub x.property)]
  exact integral_congr_ae (Eventually.of_forall fun z => (jet_apply (sk z) i x).symm)

end PlasmaLean.Circular.CoilControl
