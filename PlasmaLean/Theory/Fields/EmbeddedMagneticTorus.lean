/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.RankConverse
public import PlasmaLean.Theory.Fields.TorusFlow

/-!
# Embedded magnetic tori and their field lines

A **magnetic torus** of a field `B` in a region `D` (`MagneticTorus D B F`) is given by a
doubly periodic `C²` immersion `F : ℝ² → D`, injective modulo `ℤ²`, to which `B` is tangent and
on which `B` has no zeros. This is the boundary torus `T = ∂V` of the manuscript's Definition
(1.4), read through the coordinates `(θ, φ) ↦ Ψ(e^{2πiθ}, e^{2πiφ})` of a smooth embedding
`Ψ` of `D̄ × S¹`. The solid torus itself is not needed for the results of this file.

The field `X = B/|B|²` pulls back to a periodic `C¹` field `WX` on the parameter plane
(`wX`, `fderiv_wX`), whose flow `TorusFlow.flow` describes the field lines on `T`.

The one-forms `β = B♭` and `η = (B × K)♭`, for a rotation field `K x = a × (x − c)` with
`[K, B] = 0`, pull back to closed periodic one-forms on the plane (`betaT`, `etaT`), which have
global primitives by the Poincaré lemma (`exists_primitive_pullback`). Along the flow
`β(X) = 1` and `η(X) = 0`.

Part of N-221 (Theorem 1.2 of the exterior-rigidity manuscript).
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.PoleJet PlasmaLean.Fields.TorusFlow
open PlasmaLean.Forms

/-! ## The parametrized torus -/

/-- The first partial derivative `∂F/∂θ`. -/
def e1 (F : P → Space) (p : P) : Space := fderiv ℝ F p (1, 0)

/-- The second partial derivative `∂F/∂φ`. -/
def e2 (F : P → Space) (p : P) : Space := fderiv ℝ F p (0, 1)

theorem fderiv_apply_eq (F : P → Space) (p v : P) :
    fderiv ℝ F p v = v.1 • e1 F p + v.2 • e2 F p := by
  have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]; rfl

/-- **A magnetic torus** of `B` in `D`, parametrized by a doubly periodic immersion. -/
structure MagneticTorus (D : Set Space) (B : Space → Space) (F : P → Space) : Prop where
  contDiff : ContDiff ℝ 2 F
  periodic : Periodic2 F
  inj : ∀ p q, F p = F q → q - p ∈ latt
  immersion : ∀ p, cross (e1 F p) (e2 F p) ≠ 0
  mem : ∀ p, F p ∈ D
  tangent : ∀ p, ∃ α β : ℝ, B (F p) = α • e1 F p + β • e2 F p
  ne_zero : ∀ p, B (F p) ≠ 0

/-- The normalized field `X = B / |B|²`. -/
def fieldX (B : Space → Space) (z : Space) : Space := (‖B z‖ ^ 2)⁻¹ • B z

/-- The rotation field `K x = a × (x − c)`. -/
def rotF (a c : Space) (z : Space) : Space := cross a (z - c)

variable {D : Set Space} {B : Space → Space} {F : P → Space}

/-! ## Vector identities -/

theorem cross_coords (u v : Space) :
    cross u v 0 = u 1 * v 2 - u 2 * v 1 ∧ cross u v 1 = u 2 * v 0 - u 0 * v 2 ∧
      cross u v 2 = u 0 * v 1 - u 1 * v 0 := cross_coords' u v

/-- `‖u × v‖² = ‖u‖² ‖v‖² − ⟪u, v⟫²`. -/
theorem norm_cross_sq (u v : Space) :
    ⟪cross u v, cross u v⟫ = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  simp only [inner_coords, (cross_coords u v).1, (cross_coords u v).2.1, (cross_coords u v).2.2]
  ring

/-- Two vectors whose span meets `u × v` trivially: if `α u + β v = 0` and `u × v ≠ 0` then
`α = β = 0`. -/
theorem eq_zero_of_cross_ne {u v : Space} (h : cross u v ≠ 0) {α β : ℝ}
    (hs : α • u + β • v = 0) : α = 0 ∧ β = 0 := by
  have h1 : α • cross u v = 0 := by
    have : cross (α • u + β • v) v = 0 := by rw [hs]; simp [cross]
    rw [show cross (α • u + β • v) v = α • cross u v + β • cross v v by
      simp only [← crossBilinear_apply, map_add, map_smul, add_apply,
        smul_apply]] at this
    rwa [show cross v v = 0 by simp [cross], smul_zero, add_zero] at this
  have h2 : β • cross u v = 0 := by
    have : cross u (α • u + β • v) = 0 := by rw [hs]; simp [cross]
    rw [show cross u (α • u + β • v) = α • cross u u + β • cross u v by
      simp only [← crossBilinear_apply, map_add, map_smul]] at this
    rwa [show cross u u = 0 by simp [cross], smul_zero, zero_add] at this
  exact ⟨(smul_eq_zero.mp h1).resolve_right h, (smul_eq_zero.mp h2).resolve_right h⟩

/-- **The orthogonal frame `B, K, B × K`.** If `⟪B, K⟫ = 0`, `B, K ≠ 0` and `w` is orthogonal
to `B`, `K` and `B × K`, then `w = 0`. -/
theorem eq_zero_of_frame {b k w : Space} (hb : b ≠ 0) (hk : k ≠ 0) (hbk : ⟪b, k⟫ = 0)
    (h1 : ⟪w, b⟫ = 0) (h2 : ⟪w, k⟫ = 0) (h3 : ⟪w, cross b k⟫ = 0) : w = 0 := by
  have hb2 : ⟪b, b⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have hk2 : ⟪k, k⟫ ≠ 0 := by rwa [ne_eq, inner_self_eq_zero]
  have hbk' := hbk
  simp only [inner_coords, (cross_coords b k).1, (cross_coords b k).2.1,
    (cross_coords b k).2.2] at h1 h2 h3 hbk hb2 hk2
  set N := (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * (k 0 * k 0 + k 1 * k 1 + k 2 * k 2)
  have hN : N ≠ 0 := mul_ne_zero hb2 hk2
  have k0 : N * w 0 = 0 := by
    linear_combination (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * b 0 * h1 +
      (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * k 0 * h2 + (b 1 * k 2 - b 2 * k 1) * h3 -
      ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * k 0 + (k 0 * w 0 + k 1 * w 1 + k 2 * w 2) * b 0 -
        (b 0 * k 0 + b 1 * k 1 + b 2 * k 2) * w 0) * hbk
  have k1 : N * w 1 = 0 := by
    linear_combination (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * b 1 * h1 +
      (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * k 1 * h2 + (b 2 * k 0 - b 0 * k 2) * h3 -
      ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * k 1 + (k 0 * w 0 + k 1 * w 1 + k 2 * w 2) * b 1 -
        (b 0 * k 0 + b 1 * k 1 + b 2 * k 2) * w 1) * hbk
  have k2 : N * w 2 = 0 := by
    linear_combination (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) * b 2 * h1 +
      (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) * k 2 * h2 + (b 0 * k 1 - b 1 * k 0) * h3 -
      ((b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * k 2 + (k 0 * w 0 + k 1 * w 1 + k 2 * w 2) * b 2 -
        (b 0 * k 0 + b 1 * k 1 + b 2 * k 2) * w 2) * hbk
  exact space_ext_coords ((mul_eq_zero.mp k0).resolve_left hN |>.trans (by simp))
    ((mul_eq_zero.mp k1).resolve_left hN |>.trans (by simp))
    ((mul_eq_zero.mp k2).resolve_left hN |>.trans (by simp))

/-- `det(u, v, w) a = ⟪a, u⟫ v × w + ⟪a, v⟫ w × u + ⟪a, w⟫ u × v`. -/
theorem triple_smul (a u v w : Space) :
    ⟪cross u v, w⟫ • a = ⟪a, u⟫ • cross v w + ⟪a, v⟫ • cross w u + ⟪a, w⟫ • cross u v := by
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, inner_coords]
  fin_cases i <;>
  simp [(cross_coords u v).1, (cross_coords u v).2.1, (cross_coords u v).2.2,
    (cross_coords v w).1, (cross_coords v w).2.1, (cross_coords v w).2.2,
    (cross_coords w u).1, (cross_coords w u).2.1, (cross_coords w u).2.2] <;> ring

/-- Three vectors orthogonal to a nonzero vector have zero triple product. -/
theorem triple_eq_zero {a u v w : Space} (ha : a ≠ 0) (hu : ⟪a, u⟫ = 0) (hv : ⟪a, v⟫ = 0)
    (hw : ⟪a, w⟫ = 0) : ⟪cross u v, w⟫ = 0 := by
  have := triple_smul a u v w
  rw [hu, hv, hw] at this
  simp only [zero_smul, add_zero] at this
  exact (smul_eq_zero.mp this).resolve_right ha

theorem inner_cross_cross_left (u v : Space) : ⟪cross u v, u⟫ = 0 := by
  rw [real_inner_comm]; exact inner_cross_left_self u v

theorem inner_cross_cross_right (u v : Space) : ⟪cross u v, v⟫ = 0 := by
  rw [real_inner_comm]; exact inner_cross_right_self u v

/-! ## Basic consequences of the definition -/

namespace MagneticTorus

variable (hT : MagneticTorus D B F)
include hT

theorem e1_contDiff : ContDiff ℝ 1 (e1 F) :=
  (hT.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem e2_contDiff : ContDiff ℝ 1 (e2 F) :=
  (hT.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem fderiv_periodic : Periodic2 (fderiv ℝ F) := hT.periodic.fderiv

theorem e1_periodic : Periodic2 (e1 F) := fun p k hk => by
  simp only [e1, hT.fderiv_periodic p k hk]

theorem e2_periodic : Periodic2 (e2 F) := fun p k hk => by
  simp only [e2, hT.fderiv_periodic p k hk]

theorem continuous : Continuous F := hT.contDiff.continuous

theorem compB_contDiff (hB : VacuumField D B) : ContDiff ℝ 2 (fun p => B (F p)) :=
  hB.contDiffOn.comp_contDiff hT.contDiff hT.mem

theorem compB_periodic : Periodic2 (fun p => B (F p)) := fun p k hk => by
  simp only [hT.periodic p k hk]

/-- `F` is an immersion. -/
theorem fderiv_injective (p : P) : Function.Injective (fderiv ℝ F p) := by
  refine (injective_iff_map_eq_zero (fderiv ℝ F p)).mpr fun v hv => ?_
  rw [fderiv_apply_eq] at hv
  obtain ⟨h1, h2⟩ := eq_zero_of_cross_ne (hT.immersion p) hv
  ext <;> simp [h1, h2]

/-- The Gram determinant `‖e₁ × e₂‖²`. -/
def gramD (F : P → Space) (p : P) : ℝ := ⟪cross (e1 F p) (e2 F p), cross (e1 F p) (e2 F p)⟫

omit hT in
theorem gramD_eq (p : P) : gramD F p =
    ⟪e1 F p, e1 F p⟫ * ⟪e2 F p, e2 F p⟫ - ⟪e1 F p, e2 F p⟫ ^ 2 := norm_cross_sq _ _

theorem gramD_pos (p : P) : 0 < gramD F p := by
  unfold gramD
  rw [real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (hT.immersion p)) 2

end MagneticTorus

/-! ## The field on the parameter plane -/

/-- The pullback of `B`, by the Gram inverse. -/
def wB (B : Space → Space) (F : P → Space) (p : P) : P :=
  ((⟪e2 F p, e2 F p⟫ * ⟪e1 F p, B (F p)⟫ - ⟪e1 F p, e2 F p⟫ * ⟪e2 F p, B (F p)⟫) /
      MagneticTorus.gramD F p,
    (⟪e1 F p, e1 F p⟫ * ⟪e2 F p, B (F p)⟫ - ⟪e1 F p, e2 F p⟫ * ⟪e1 F p, B (F p)⟫) /
      MagneticTorus.gramD F p)

/-- The pullback of `X = B/|B|²`. -/
def wX (B : Space → Space) (F : P → Space) (p : P) : P := (‖B (F p)‖ ^ 2)⁻¹ • wB B F p

namespace MagneticTorus

variable (hT : MagneticTorus D B F)
include hT

theorem fderiv_wB (p : P) : fderiv ℝ F p (wB B F p) = B (F p) := by
  obtain ⟨α, β, hαβ⟩ := hT.tangent p
  have hD := hT.gramD_pos p
  have hDe := gramD_eq (F := F) p
  have hw : wB B F p = (α, β) := by
    have h1 : ⟪e1 F p, B (F p)⟫ = α * ⟪e1 F p, e1 F p⟫ + β * ⟪e1 F p, e2 F p⟫ := by
      rw [hαβ, inner_add_right, inner_smul_right, inner_smul_right]
    have h2 : ⟪e2 F p, B (F p)⟫ = α * ⟪e1 F p, e2 F p⟫ + β * ⟪e2 F p, e2 F p⟫ := by
      rw [hαβ, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm (e1 F p) (e2 F p)]
    simp only [wB, h1, h2, Prod.mk.injEq]
    constructor <;> rw [div_eq_iff hD.ne', hDe] <;> ring
  rw [hw, fderiv_apply_eq, hαβ]

theorem fderiv_wX (p : P) : fderiv ℝ F p (wX B F p) = fieldX B (F p) := by
  rw [wX, map_smul, hT.fderiv_wB, fieldX]

theorem norm_sq_pos (p : P) : 0 < ‖B (F p)‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr (hT.ne_zero p)) 2

theorem wX_contDiff (hB : VacuumField D B) : ContDiff ℝ 1 (wX B F) := by
  have hBF : ContDiff ℝ 1 (fun p => B (F p)) := (hT.compB_contDiff hB).of_le (by norm_num)
  have h1 := hT.e1_contDiff
  have h2 := hT.e2_contDiff
  have hg : ContDiff ℝ 1 (gramD F) := by
    unfold gramD
    have hc : ContDiff ℝ 1 (fun p => cross (e1 F p) (e2 F p)) :=
      (crossBilinear.contDiff.comp h1).clm_apply h2
    exact hc.inner ℝ hc
  have hgne : ∀ p, gramD F p ≠ 0 := fun p => (hT.gramD_pos p).ne'
  have hn : ContDiff ℝ 1 (fun p => (‖B (F p)‖ ^ 2)⁻¹) := by
    have : (fun p => (‖B (F p)‖ ^ 2)⁻¹) = fun p => (⟪B (F p), B (F p)⟫)⁻¹ :=
      funext fun p => by rw [real_inner_self_eq_norm_sq]
    rw [this]
    refine (hBF.inner ℝ hBF).inv fun p => ?_
    rw [real_inner_self_eq_norm_sq]; exact (hT.norm_sq_pos p).ne'
  unfold wX wB
  refine hn.smul (ContDiff.prodMk ?_ ?_)
  · exact ((((h2.inner ℝ h2).mul (h1.inner ℝ hBF)).sub
      ((h1.inner ℝ h2).mul (h2.inner ℝ hBF))).div hg hgne)
  · exact ((((h1.inner ℝ h1).mul (h2.inner ℝ hBF)).sub
      ((h1.inner ℝ h2).mul (h1.inner ℝ hBF))).div hg hgne)

theorem wX_periodic : Periodic2 (wX B F) := fun p k hk => by
  simp only [wX, wB, gramD, hT.e1_periodic p k hk, hT.e2_periodic p k hk, hT.periodic p k hk]

theorem pField (hB : VacuumField D B) : PField (wX B F) := ⟨hT.wX_contDiff hB, hT.wX_periodic⟩

end MagneticTorus

/-! ## Pulled-back closed one-forms -/

/-- The pullback `F^*(G♭)` of the one-form dual to a vector field `G`. -/
def pullForm (G : Space → Space) (F : P → Space) (p : P) : P →L[ℝ] ℝ :=
  (innerSL ℝ (G (F p))).comp (fderiv ℝ F p)

theorem pullForm_apply (G : Space → Space) (F : P → Space) (p v : P) :
    pullForm G F p v = ⟪G (F p), fderiv ℝ F p v⟫ := rfl

theorem pullForm_periodic {G : Space → Space} (hF : Periodic2 F) : Periodic2 (pullForm G F) :=
  fun p k hk => by simp only [pullForm, hF p k hk, hF.fderiv p k hk]

/-- **Poincaré lemma for a pulled-back closed form.** If `G` has symmetric derivative on an open
set containing the image of the `C²` map `F`, then `F^*(G♭)` has a global primitive. -/
theorem exists_primitive_pullback {G : Space → Space} {G' : Space → Space →L[ℝ] Space}
    {O : Set Space} (hFO : ∀ p, F p ∈ O) (hF : ContDiff ℝ 2 F)
    (hG : ∀ z ∈ O, HasFDerivAt G (G' z) z) (hsym : ∀ z ∈ O, ∀ u v, ⟪G' z u, v⟫ = ⟪G' z v, u⟫) :
    ∃ U : P → ℝ, ∀ p, HasFDerivAt U (pullForm G F p) p := by
  have hd : ∀ p, HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p := fun p =>
    (((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p).hasFDerivAt
  have hc : ∀ p, HasFDerivAt (fun p => innerSL ℝ (G (F p)))
      ((innerSL ℝ).comp ((G' (F p)).comp (fderiv ℝ F p))) p := fun p =>
    (innerSL ℝ).hasFDerivAt.comp p ((hG _ (hFO p)).comp p
      ((hF.differentiable (by norm_num)) p).hasFDerivAt)
  have hω : ∀ p, HasFDerivAt (pullForm G F) _ p := fun p => (hc p).clm_comp (hd p)
  obtain ⟨U, hU⟩ :=
    (convex_univ : Convex ℝ (univ : Set P)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (fun p _ => (hω p).differentiableAt.differentiableWithinAt) (fun p _ x y => by
      rw [(hω p).fderiv]
      have hs := (hF.contDiffAt (x := p)).isSymmSndFDerivAt (n := 2) (by simp) x y
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply]
      rw [hs, hsym _ (hFO p)])
  exact ⟨U, fun p => hU p (mem_univ p)⟩

end PlasmaLean.Fields.MagTorus
