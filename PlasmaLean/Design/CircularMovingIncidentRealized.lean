/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPhysicalEquilibrium
public import PlasmaLean.Sanity.Vacuum

/-! # Vacuum realization of the incident dipole path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields Vacuum
open scoped ContDiff RealInnerProductSpace

private theorem inv_curl {x : Space} (hx : x ≠ 0) :
    curlCLM (fderiv ℝ inverseCube x) = 0 := by
  change curl _ = 0
  rw [← Sanity.curlOp_eq_curl,curlOp_eq_zero_iff]
  intro i j
  simpa [coordVec] using fderiv_inverseCube_symm hx (coordVec j) (coordVec i)

private theorem second_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Space →L[ℝ] Space) →L[ℝ] E)
    (zero : ∀ z : Space, z ≠ 0 → L (fderiv ℝ inverseCube z) = 0)
    {x : Space} (hx : x ≠ 0) (a : Space) :
    L (fderiv ℝ (fderiv ℝ inverseCube) x a) = 0 := by
  have d := (inverseCube_contDiffOn.contDiffAt (isOpen_ne.mem_nhds hx)).fderiv_right
    (m := 1) (by simp)
  have eq : L ∘ fderiv ℝ inverseCube =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz using zero z hz
  have de := eq.fderiv_eq (𝕜 := ℝ)
  rw [(L.hasFDerivAt.comp x (d.differentiableAt one_ne_zero).hasFDerivAt).fderiv,
    fderiv_const_apply] at de
  exact DFunLike.congr_fun de a

/-- A point dipole is a vacuum field off its centre. Differentiating both
Maxwell identities for the inverse cube kernel gives the two equations. -/
theorem dipole_vacuum (μ : ℝ) (y u v : Space) :
    VacuumField {y}ᶜ (dipole μ y u v) := by
  have op : IsOpen ({y}ᶜ : Set Space) := isClosed_singleton.isOpen_compl
  have sm (x : Space) (h : x ∈ ({y}ᶜ : Set Space)) : ContDiffAt ℝ ∞ inverseCube (x-y) :=
    inverseCube_contDiffOn.contDiffAt (isOpen_ne.mem_nhds (sub_ne_zero.mpr h))
  have eq (x : Space) (h : x ∈ ({y}ᶜ : Set Space)) :
      dipole μ y u v =ᶠ[𝓝 x] fun z => (-μ/4) • fderiv ℝ inverseCube (z-y) (cross u v) := by
    filter_upwards [op.mem_nhds h] with z hz using dipole_value μ y u v hz
  have df (x : Space) (h : x ∈ ({y}ᶜ : Set Space)) :
      fderiv ℝ (dipole μ y u v) x =
        (-μ/4) • (fderiv ℝ (fderiv ℝ inverseCube) (x-y) (cross u v)) := by
    have d := ((sm x h).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have dc := d.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    rw [(eq x h).fderiv_eq]
    change fderiv ℝ ((-μ/4) • (fun z => (fderiv ℝ inverseCube ∘ fun x => id x - y) z
      (cross u v))) x = _
    rw [fderiv_const_smul (dc.differentiableAt.clm_apply (differentiableAt_const _)),
      fderiv_clm_apply dc.differentiableAt (differentiableAt_const _),dc.fderiv]
    ext1 w
    simp [(sm x h).isSymmSndFDerivAt (by simp) w (cross u v)]
  refine ⟨op,fun x h => ContDiffAt.contDiffWithinAt ?_,fun x h => ?_,fun x h => ?_⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ (eq x h)
    exact (contDiffAt_const (c := -μ/4)).smul ((((sm x h).fderiv_right (m := 2) (by simp)).comp x
      (contDiffAt_id.sub contDiffAt_const)).clm_apply (contDiffAt_const (c := cross u v)))
  · rw [fieldDiv,df x h,Sanity.divOp_eq_divergence,divergence,map_smul,
      second_vanish divergenceCLM (fun _ hz => divergence_inverseCube hz)
        (sub_ne_zero.mpr h),smul_zero]
  · rw [fieldCurl,df x h,Sanity.curlOp_eq_curl,curl,map_smul,
      second_vanish curlCLM (fun _ hz => inv_curl hz) (sub_ne_zero.mpr h),smul_zero]

end PlasmaLean.Circular.CoilControl

namespace PlasmaLean.Circular.Construction.Flow.Persist.TraceProduct
open Set Filter Topology Fields Vacuum CoilControl Frequency
open scoped ContDiff

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

omit [CompactSpace ↥K] in
private theorem jet_sum {F G : Space → Space}
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ F x) (k : ∀ x ∈ K, ContDiffAt ℝ ∞ G x) :
    jet K n (F+G) = jet K n F + jet K n G := by
  funext j
  apply ContinuousMap.ext
  intro x
  change jet K n (F+G) j x = jet K n F j x + jet K n G j x
  rw [jet_apply (f := F+G) (fun y hy => (h y hy).add (k y hy)),jet_apply h,jet_apply k]
  exact iteratedFDeriv_add_apply ((h x x.property).of_le (by simp))
    ((k x x.property).of_le (by simp))

/-- The incident line is realized at every parameter, on a fixed open set
obtained by removing the centre of the dipole. -/
theorem incident_realized (incl : loopSpan K n μ ≤ V) {h : V} {H : Space → Space}
    {Ω : Set Space} (hh : (h : Jet K n) = jet K n H) (vac : VacuumField Ω H)
    (sub : K ⊆ Ω) (z : Frame K) (t : ℝ) :
    ∃ (U : Set Space) (Y : Space → Space), K ⊆ U ∧ VacuumField U Y ∧
      ((incidentPath SurfacePair h (dipoleJet incl z) t).2 : Jet K n) = jet K n Y := by
  let U : Set Space := Ω ∩ {z.centre}ᶜ
  have op : IsOpen U := vac.isOpen.inter isClosed_singleton.isOpen_compl
  have inc : K ⊆ U := fun x hx => ⟨sub hx,fun e => z.outside ((show x = z.centre from e) ▸ hx)⟩
  let D := dipole μ z.centre z.u z.v
  have d : VacuumField U D := (dipole_vacuum μ z.centre z.u z.v).mono op inter_subset_right
  refine ⟨U,H + t • D,inc,(vac.mono op inter_subset_left).add (d.smul t),?_⟩
  change (h : Jet K n) + t • jet K n D = _
  rw [hh,jet_sum (fun x hx => (vac.analyticOnNhd x (sub hx)).contDiffAt)
    (fun x hx => ((d.smul t).analyticOnNhd x (inc hx)).contDiffAt)]
  exact congrArg (jet K n H + ·) (jet_smul n
    (fun x hx => (d.analyticOnNhd x (inc hx)).contDiffAt) t).symm

end PlasmaLean.Circular.Construction.Flow.Persist.TraceProduct
