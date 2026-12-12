/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSAxisObstruction
public import PlasmaLean.Theory.Fields.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic continuation of the rank identity and of rotational symmetry (Q-40, step 1)

Source: the period-rigidity note (`sources/period-rigidity.pdf`), Sections 1 and 16; assessment
N-219, question Q-40.

A vacuum field has zero vector Laplacian (`VacuumField.laplacian_eq_zero`), so it is harmonic
(`VacuumField.harmonicOnNhd`) and, by TauCeti's theorem that harmonic functions on Euclidean
space are real analytic (`InnerProductSpace.HarmonicOnNhd.analyticOnNhd`), real analytic
(`VacuumField.analyticOnNhd`). Every quantity built from `B` and its derivatives by
differentiation and bilinear operations is then analytic, in particular the rank form
`R(B) = ∇q · (∇p × ∇w)` (`VacuumField.analyticOnNhd_rankForm`).

The identity principle then gives the two continuation steps of the note:

* `VacuumField.rankForm_eq_zero_of_weakQS` (note §1): if `B` is a vacuum field on a connected open
  set `D` and is weakly quasisymmetric on some nonempty open subset `T` (with a `C²` potential),
  then `R(B) = 0` on **all** of `D`, not only on `T`.
* `VacuumField.lieBracket_eq_zero_of_eventually`, `VacuumField.inner_eq_zero_of_eventually`
  (note §16, first sentence): for an analytic vector field `K` (such as a rotation generator),
  if `[K, B] = 0`, respectively `K · B = 0`, near one point of a connected `D`, then on all of `D`.
  So a rotational symmetry of the far field holds throughout the vacuum region connected to it.

Not formalized: that a decaying vacuum field with `R(B) ≡ 0` is rotationally symmetric in the far
field (note §10–15), which needs the expansion of exterior harmonic functions at infinity
(Kelvin transform), not available in Mathlib or TauCeti.
-/

open scoped RealInnerProductSpace Topology Laplacian
open InnerProductSpace WithLp Filter Set

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSRank

open PlasmaLean.Vacuum

/-! ## Vacuum fields are harmonic and analytic -/

/-- **The vector Laplacian of a vacuum field vanishes.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.laplacian_eq_zero {Ω : Set Euclid3}
    {B : Euclid3 → Euclid3} (hB : VacuumField Ω B) {x : Euclid3} (hx : x ∈ Ω) : Δ B x = 0 := by
  have hnhds : Ω ∈ 𝓝 x := hB.isOpen.mem_nhds hx
  have hC : ∀ y ∈ Ω, ContDiffAt ℝ 2 B y := fun y hy =>
    hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hy)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ B) x :=
    ((hC x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDe : ∀ v, DifferentiableAt ℝ (fun y => fderiv ℝ B y v) x := fun v =>
    hD2.clm_apply (differentiableAt_const v)
  have hP : ∀ v k, DifferentiableAt ℝ (fun y => fderiv ℝ B y v k) x := fun v k =>
    (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).differentiableAt.comp x (hDe v)
  set H : Euclid3 →L[ℝ] Euclid3 →L[ℝ] Euclid3 := fderiv ℝ (fderiv ℝ B) x with hHdef
  have hsymm : ∀ v w, H v w = H w v := (hC x hx).isSymmSndFDerivAt (by simp)
  have hH : ∀ v w, fderiv ℝ (fun y => fderiv ℝ B y w) x v = H v w :=
    fderiv_fderiv_apply_eq hD2
  have hvecLap : ∀ i, ∑ j : Fin 3, H (coordVec j) (coordVec j) i = 0 := by
    intro i
    have step : ∀ j, H (coordVec j) (coordVec j) i =
        fderiv ℝ (fun y => fderiv ℝ B y (coordVec j) j) x (coordVec i) := by
      intro j
      have hev : (fun y => fderiv ℝ B y (coordVec j) i) =ᶠ[𝓝 x]
          (fun y => fderiv ℝ B y (coordVec i) j) :=
        Filter.mem_of_superset hnhds fun y hy =>
          (curlOp_eq_zero_iff _).1 (hB.curl_eq_zero y hy) i j
      rw [← hH, ← fderiv_coord_apply (hDe _), hev.fderiv_eq, fderiv_coord_apply (hDe _), hH,
        hsymm, ← hH, fderiv_coord_apply (hDe _)]
    simp_rw [step]
    rw [← sum_apply, ← fderiv_fun_sum (u := Finset.univ)
      (A := fun j y => fderiv ℝ B y (coordVec j) j) fun j _ => hP _ _]
    have hev : (fun y => ∑ j : Fin 3, fderiv ℝ B y (coordVec j) j) =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.mem_of_superset hnhds fun y hy => hB.div_eq_zero y hy
    rw [hev.fderiv_eq]
    simp
  rw [laplacian_eq_sum_fderiv_fderiv]
  ext i
  simpa [Finset.sum_apply] using hvecLap i

/-- **A vacuum field is harmonic** on its region. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.harmonicOnNhd {Ω : Set Euclid3}
    {B : Euclid3 → Euclid3} (hB : VacuumField Ω B) : HarmonicOnNhd B Ω := by
  intro x hx
  refine ⟨hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hx), ?_⟩
  exact Filter.mem_of_superset (hB.isOpen.mem_nhds hx) fun y hy => hB.laplacian_eq_zero hy

/-- **A vacuum field is real analytic** on its region (TauCeti: harmonic ⇒ analytic). -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.analyticOnNhd {Ω : Set Euclid3}
    {B : Euclid3 → Euclid3} (hB : VacuumField Ω B) : AnalyticOnNhd ℝ B Ω :=
  hB.harmonicOnNhd.analyticOnNhd

/-! ## Analyticity of the rank form -/

section Analytic

variable {s : Set Space}

theorem analyticOnNhd_bilinear {E F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] F →L[ℝ] G) {f : Space → E} {g : Space → F}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun y => L (f y) (g y)) s := fun y hy => by
  have h1 : AnalyticAt ℝ (fun p : E × F => L p.1 p.2) (f y, g y) := L.analyticAt_bilinear _
  exact AnalyticAt.comp (g := fun p : E × F => L p.1 p.2) (f := fun x => (f x, g x)) h1
    ((hf y hy).prod (hg y hy))

theorem analyticOnNhd_along {V : Space → Space} {f : Space → ℝ}
    (hV : AnalyticOnNhd ℝ V s) (hf : AnalyticOnNhd ℝ f s) : AnalyticOnNhd ℝ (along V f) s := by
  have h := analyticOnNhd_bilinear (s := s) (ContinuousLinearMap.apply ℝ ℝ) hV
    (hf.fderiv)
  exact h

theorem analyticOnNhd_gradient {f : Space → ℝ} (hf : AnalyticOnNhd ℝ f s) :
    AnalyticOnNhd ℝ (gradient f) s := fun y hy =>
  ((toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (hf.fderiv y hy)

theorem analyticOnNhd_qB {B : Space → Space} (hB : AnalyticOnNhd ℝ B s) :
    AnalyticOnNhd ℝ (qB B) s := by
  have h := analyticOnNhd_bilinear (s := s) (innerSL ℝ (E := Space)) hB hB
  have e : (fun y => innerSL ℝ (B y) (B y)) = qB B := by
    funext y; simp [qB]
  rwa [e] at h

/-- **The rank form of an analytic field is analytic.** -/
theorem analyticOnNhd_rankForm {B : Space → Space}
    (hB : AnalyticOnNhd ℝ B s) : AnalyticOnNhd ℝ (rankForm B) s := by
  have hq := analyticOnNhd_qB hB
  have hp : AnalyticOnNhd ℝ (pB B) s := analyticOnNhd_along hB hq
  have hw : AnalyticOnNhd ℝ (wB B) s := analyticOnNhd_along hB hp
  have hcross := analyticOnNhd_bilinear (s := s) crossBilinear
    (analyticOnNhd_gradient hp) (analyticOnNhd_gradient hw)
  have h := analyticOnNhd_bilinear (s := s) (innerSL ℝ (E := Space))
    (analyticOnNhd_gradient hq) hcross
  exact h

end Analytic

/-! ## Continuation -/

/-- **The rank identity on the whole vacuum region** (note §1). If `B` is a vacuum field on a
connected open set `D` and is weakly quasisymmetric on a nonempty open subset `T ⊆ D` (with a
`C²` potential), then `R(B) = 0` everywhere on `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rankForm_eq_zero_of_weakQS {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B) (hD : IsPreconnected D)
    (hTD : T ⊆ D) (hT : IsOpen T) {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T)
    (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) : ∀ x ∈ D, rankForm B x = 0 := by
  have hA := hB.analyticOnNhd
  have hB3 : ContDiffOn ℝ 3 B T := fun y hy =>
    ((hA y (hTD hy)).contDiffAt).contDiffWithinAt
  have hzero : rankForm B =ᶠ[𝓝 x₀] 0 :=
    Filter.mem_of_superset (hT.mem_nhds hx₀) fun y hy =>
      h.rankForm_eq_zero hT hB3 (fun z hz => hB.div_eq_zero z (hTD hz)) hψ hy
  exact fun x hx => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (analyticOnNhd_rankForm hA) hD (hTD hx₀) hzero hx

/-- **Continuation of a symmetry** (note §16). For an analytic vector field `K` on a connected
vacuum region `D` (for example a rotation generator), if `[K, B] = 0` near one point of `D`, then
`[K, B] = 0` on all of `D`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.lieBracket_eq_zero_of_eventually {D : Set Space}
    {B K : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    (hK : AnalyticOnNhd ℝ K D) {x₀ : Space} (hx₀ : x₀ ∈ D)
    (h0 : VectorField.lieBracket ℝ K B =ᶠ[𝓝 x₀] 0) :
    ∀ x ∈ D, VectorField.lieBracket ℝ K B x = 0 := by
  have hA := hB.analyticOnNhd
  have hbr : AnalyticOnNhd ℝ (VectorField.lieBracket ℝ K B) D := by
    have h1 := analyticOnNhd_bilinear (s := D) (ContinuousLinearMap.apply ℝ Space) hK hA.fderiv
    have h2 := analyticOnNhd_bilinear (s := D) (ContinuousLinearMap.apply ℝ Space) hA hK.fderiv
    rw [VectorField.lieBracket_eq]
    exact h1.sub h2
  exact fun x hx => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hbr hD hx₀ h0 hx

/-- **Continuation of `K · B = 0`** (note §16). -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.inner_eq_zero_of_eventually {D : Set Space}
    {B K : Space → Space} (hB : VacuumField D B) (hD : IsPreconnected D)
    (hK : AnalyticOnNhd ℝ K D) {x₀ : Space} (hx₀ : x₀ ∈ D)
    (h0 : (fun x => ⟪K x, B x⟫) =ᶠ[𝓝 x₀] 0) : ∀ x ∈ D, ⟪K x, B x⟫ = 0 := by
  have h := analyticOnNhd_bilinear (s := D) (innerSL ℝ (E := Space)) hK hB.analyticOnNhd
  have h' : AnalyticOnNhd ℝ (fun x => ⟪K x, B x⟫) D := h
  exact fun x hx => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero h' hD hx₀ h0 hx

end PlasmaLean.Fields.QSRank
