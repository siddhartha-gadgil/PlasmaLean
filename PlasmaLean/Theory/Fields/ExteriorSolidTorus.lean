/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.EmbeddedMagneticTorus
public import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
public import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The solid torus bounded by a magnetic torus

The illustrated exterior-rigidity manuscript (Gadgil–Pingali,
`sources/ExteriorRigidity-illustrated.tex`, §1.2 "How to count the two turns") takes
`T = ∂V`, where `V` is the image of a smooth embedding of `D̄ × S¹` in `ℝ³`, and
`E = ℝ³ ∖ int V`. We read such an embedding through the covering `ℂ × ℝ → ℂ × S¹`:

* `SolidTorusMap Ψ`: `Ψ : ℂ × ℝ → ℝ³` is `C²`, `1`-periodic in the second variable, injective on
  `D̄ × [0, 1)` modulo the period, and an immersion at every point of `D̄ × ℝ`.

The boundary parametrization `torusParam Ψ (θ, φ) = Ψ (e^{2πiθ}, φ)` is then an embedded
`C²` torus in the sense of `MagneticTorus` (`SolidTorusMap.contDiff_torusParam`,
`periodic_torusParam`, `inj_torusParam`, `immersion_torusParam`). The descended map
`solidMap Ψ : D̄ × S¹ → ℝ³` is a Tau Ceti solid torus neighbourhood of its core
(`SolidTorusMap.isSolidTorusNeighborhood`): it is an embedding, and the open solid torus has
open image by the inverse function theorem. The frontier of the exterior
`E = (solidMap Ψ '' {‖w‖ < 1})ᶜ` is the torus `range (torusParam Ψ)` (`frontier_exterior`), and
the framing of that torus by `solidMap Ψ` is the parametrization `torusParam Ψ`
(`exteriorFrontierHomeomorph_turn`).

Finally the reduced homology of `ℝ³` vanishes in degrees one and two (`isZero_H₁_space`,
`isZero_H₂_space`), the hypotheses of Tau Ceti's computation of the preferred longitude.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.TorusFlow TauCeti CategoryTheory
open CategoryTheory.Limits

/-! ## The turn map `ℝ → S¹` -/

/-- `φ ↦ e^{2πiφ}`. -/
noncomputable def turn (φ : ℝ) : Circle := Circle.exp (2 * Real.pi * φ)

theorem coe_turn (φ : ℝ) : (turn φ : ℂ) = Complex.exp (↑(2 * Real.pi * φ) * Complex.I) := by
  simp [turn, Circle.coe_exp]

theorem turn_eq_turn {φ ψ : ℝ} : turn φ = turn ψ ↔ ∃ n : ℤ, φ = ψ + n := by
  rw [turn, turn, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ hπ
    linarith
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

theorem turn_add_int (φ : ℝ) (n : ℤ) : turn (φ + n) = turn φ := turn_eq_turn.mpr ⟨n, rfl⟩

theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

theorem surjective_turn : Function.Surjective turn := fun z => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨t / (2 * Real.pi), by rw [turn]; congr 1; field_simp⟩

theorem isOpenMap_turn : IsOpenMap turn := by
  have h : IsOpenMap fun φ : ℝ => 2 * Real.pi * φ :=
    (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
  exact isLocalHomeomorph_circleExp.isOpenMap.comp h

/-- A chosen lift of a point of the circle. -/
noncomputable def turnLift (z : Circle) : ℝ := (surjective_turn z).choose

@[simp] theorem turn_turnLift (z : Circle) : turn (turnLift z) = z :=
  (surjective_turn z).choose_spec

/-! ## Smooth embeddings of the solid torus -/

/-- **A smooth embedding of `D̄ × S¹`**, read through the covering `ℂ × ℝ`: a `C²` map,
`1`-periodic in the second variable, injective on `D̄ × ℝ` modulo the period, and an immersion
along `D̄ × ℝ`. -/
structure SolidTorusMap (Ψ : ℂ × ℝ → Space) : Prop where
  contDiff : ContDiff ℝ 2 Ψ
  periodic : ∀ x : ℂ × ℝ, Ψ (x.1, x.2 + 1) = Ψ x
  inj : ∀ x y : ℂ × ℝ, ‖x.1‖ ≤ 1 → ‖y.1‖ ≤ 1 → Ψ x = Ψ y → x.1 = y.1 ∧ ∃ n : ℤ, y.2 = x.2 + n
  immersion : ∀ x : ℂ × ℝ, ‖x.1‖ ≤ 1 → Function.Injective (fderiv ℝ Ψ x)

/-- The boundary torus `(θ, φ) ↦ Ψ (e^{2πiθ}, φ)`. -/
noncomputable def torusParam (Ψ : ℂ × ℝ → Space) (p : P) : Space := Ψ ((turn p.1 : ℂ), p.2)

/-- The solid torus map `D̄ × S¹ → ℝ³` induced by `Ψ`. -/
noncomputable def solidMap (Ψ : ℂ × ℝ → Space) (x : SolidTorus) : Space :=
  Ψ ((x.1 : ℂ), turnLift x.2)

/-- The core circle of the solid torus. -/
noncomputable def solidCore (Ψ : ℂ × ℝ → Space) (z : Circle) : Space := solidMap Ψ (0, z)

namespace SolidTorusMap

variable {Ψ : ℂ × ℝ → Space} (hΨ : SolidTorusMap Ψ)
include hΨ

theorem continuous : Continuous Ψ := hΨ.contDiff.continuous

theorem periodic_int (w : ℂ) (φ : ℝ) (n : ℤ) : Ψ (w, φ + n) = Ψ (w, φ) := by
  have hp : Function.Periodic (fun φ => Ψ (w, φ)) 1 := fun φ => hΨ.periodic (w, φ)
  simpa using hp.int_mul n φ

theorem apply_eq_of_turn_eq {w : ℂ} {φ ψ : ℝ} (h : turn φ = turn ψ) : Ψ (w, φ) = Ψ (w, ψ) := by
  obtain ⟨n, rfl⟩ := turn_eq_turn.mp h
  exact hΨ.periodic_int w ψ n

theorem solidMap_turn (u : closedBall (0 : ℂ) 1) (φ : ℝ) :
    solidMap Ψ (u, turn φ) = Ψ ((u : ℂ), φ) :=
  hΨ.apply_eq_of_turn_eq (turn_turnLift _)

/-! ### The boundary torus -/

theorem torusParam_eq (p : P) :
    torusParam Ψ p = solidMap Ψ (SolidTorus.boundaryInclusion (turn p.1, turn p.2)) := by
  rw [solidMap, SolidTorus.coe_boundaryInclusion_fst, SolidTorus.boundaryInclusion_snd]
  exact (hΨ.apply_eq_of_turn_eq (turn_turnLift _)).symm

omit hΨ in
theorem contDiff_turn_coe : ContDiff ℝ 2 fun θ : ℝ => (turn θ : ℂ) := by
  simp only [coe_turn]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

theorem contDiff_torusParam : ContDiff ℝ 2 (torusParam Ψ) :=
  hΨ.contDiff.comp ((contDiff_turn_coe.comp contDiff_fst).prodMk contDiff_snd)

theorem periodic_torusParam : Periodic2 (torusParam Ψ) := by
  rintro p _ ⟨m, n, rfl⟩
  simp only [torusParam, Prod.fst_add, Prod.snd_add, turn_add_int]
  exact hΨ.periodic_int _ _ n

theorem inj_torusParam (p q : P) (h : torusParam Ψ p = torusParam Ψ q) : q - p ∈ latt := by
  obtain ⟨h1, n, hn⟩ := hΨ.inj _ _ (by simp) (by simp) h
  obtain ⟨m, hm⟩ := turn_eq_turn.mp (Subtype.ext h1.symm)
  exact ⟨m, n, Prod.ext (by simp only [Prod.fst_sub]; linarith)
    (by simp only [Prod.snd_sub]; dsimp only at hn; linarith)⟩

omit hΨ in
/-- The derivative of `θ ↦ e^{2πiθ}`. -/
theorem hasDerivAt_turn (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (turn θ : ℂ)) (2 * Real.pi * Complex.I * (turn θ : ℂ)) θ := by
  have h := (((hasDerivAt_id θ).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  have h' := (Complex.hasDerivAt_exp _).comp θ h
  have hfun : (fun θ : ℝ => (turn θ : ℂ)) =
      Complex.exp ∘ fun y : ℝ => ((2 * Real.pi * id y : ℝ) : ℂ) * Complex.I :=
    funext fun y => coe_turn y
  rw [hfun]
  convert h' using 1
  rw [coe_turn]
  simp only [id, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

omit hΨ in
theorem linearIndependent_ofLp {u v : Space} (h : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![WithLp.ofLp u, WithLp.ofLp v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  apply h s t
  apply WithLp.ofLp_injective
  simpa using hst

theorem immersion_torusParam (p : P) : cross (e1 (torusParam Ψ) p) (e2 (torusParam Ψ) p) ≠ 0 := by
  set x : ℂ × ℝ := ((turn p.1 : ℂ), p.2)
  set L := fderiv ℝ Ψ x
  set c : ℂ := 2 * Real.pi * Complex.I * (turn p.1 : ℂ)
  set J : P →L[ℝ] ℂ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΨd : HasFDerivAt Ψ L x :=
    ((hΨ.contDiff.differentiable (by norm_num)) x).hasFDerivAt
  have hj : HasFDerivAt (fun q : P => ((turn q.1 : ℂ), q.2)) J p :=
    (((hasDerivAt_turn p.1).hasFDerivAt.comp p hasFDerivAt_fst)).prodMk hasFDerivAt_snd
  have hF : fderiv ℝ (torusParam Ψ) p = L.comp J := (hΨd.comp p hj).fderiv
  have he1 : e1 (torusParam Ψ) p = L (c, 0) := by
    rw [e1, hF, ContinuousLinearMap.comp_apply]
    congr 1
    simp [J]
  have he2 : e2 (torusParam Ψ) p = L (0, 1) := by
    rw [e2, hF, ContinuousLinearMap.comp_apply]
    congr 1
    simp [J]
  have hinj := hΨ.immersion x (by simp [x])
  have hli : LinearIndependent ℝ ![e1 (torusParam Ψ) p, e2 (torusParam Ψ) p] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [he1, he2, ← L.map_smul, ← L.map_smul, ← L.map_add] at hst
    have h0 := hinj (hst.trans L.map_zero.symm)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, Prod.mk_eq_zero,
      smul_eq_mul, mul_one, mul_zero] at h0
    refine ⟨?_, h0.2⟩
    have h1 := h0.1
    rw [Complex.real_smul] at h1
    have hπ : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
    exact_mod_cast (mul_eq_zero.mp h1).resolve_right hπ
  intro h0
  have h1 : crossProduct (WithLp.ofLp (e1 (torusParam Ψ) p)) (WithLp.ofLp (e2 (torusParam Ψ) p)) =
      0 := by
    have := congrArg WithLp.ofLp h0
    simpa [cross] using this
  exact crossProduct_ne_zero_iff_linearIndependent.mpr (linearIndependent_ofLp hli) h1

/-! ### The solid torus neighbourhood -/

theorem continuous_solidMap : Continuous (solidMap Ψ) := by
  have hq : IsOpenQuotientMap (Prod.map (id : closedBall (0 : ℂ) 1 → _) turn) :=
    IsOpenQuotientMap.prodMap .id ⟨surjective_turn, continuous_turn, isOpenMap_turn⟩
  refine hq.isQuotientMap.continuous_iff.mpr ?_
  have : solidMap Ψ ∘ Prod.map id turn = fun x : closedBall (0 : ℂ) 1 × ℝ => Ψ ((x.1 : ℂ), x.2) :=
    funext fun x => hΨ.solidMap_turn x.1 x.2
  rw [this]
  exact hΨ.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

theorem injective_solidMap : Function.Injective (solidMap Ψ) := by
  rintro ⟨u, z⟩ ⟨u', z'⟩ h
  obtain ⟨h1, n, hn⟩ := hΨ.inj _ _ (mem_closedBall_zero_iff.mp u.property)
    (mem_closedBall_zero_iff.mp u'.property) h
  refine Prod.ext (Subtype.ext h1) ?_
  rw [← turn_turnLift z, ← turn_turnLift z']
  dsimp only at hn
  rw [hn, turn_add_int]

theorem isEmbedding_solidMap : IsEmbedding (solidMap Ψ) :=
  (hΨ.continuous_solidMap.isClosedEmbedding hΨ.injective_solidMap).isEmbedding

/-- **Inverse function theorem.** `Ψ` maps open subsets of `D̄ × ℝ` to open sets. -/
theorem isOpen_image {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hUD : ∀ x ∈ U, ‖x.1‖ ≤ 1) :
    IsOpen (Ψ '' U) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hdim : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ Space := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
      finrank_euclideanSpace_fin]
  set e : (ℂ × ℝ) ≃L[ℝ] Space :=
    (LinearMap.linearEquivOfInjective (fderiv ℝ Ψ x).toLinearMap
      (hΨ.immersion x (hUD x hx)) hdim).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt Ψ (e : (ℂ × ℝ) →L[ℝ] Space) x := by
    have := hΨ.contDiff.contDiffAt.hasStrictFDerivAt_fderiv (x := x) (by norm_num)
    exact this.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  rw [← hs.map_nhds_eq_of_equiv]
  exact image_mem_map (hU.mem_nhds hx)

theorem image_open_eq :
    solidMap Ψ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} = Ψ '' {x : ℂ × ℝ | ‖x.1‖ < 1} := by
  ext y
  constructor
  · rintro ⟨⟨u, z⟩, hu, rfl⟩
    exact ⟨((u : ℂ), turnLift z), hu, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(⟨x.1, mem_closedBall_zero_iff.mpr (le_of_lt hx)⟩, turn x.2), hx, ?_⟩
    exact hΨ.solidMap_turn _ _

theorem isSolidTorusNeighborhood : IsSolidTorusNeighborhood (solidCore Ψ) (solidMap Ψ) where
  isEmbedding := hΨ.isEmbedding_solidMap
  apply_zero _ := rfl
  isOpen_image := by
    rw [hΨ.image_open_eq]
    exact hΨ.isOpen_image (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
      fun x hx => le_of_lt hx

theorem range_torusParam :
    range (torusParam Ψ) = range (solidMap Ψ ∘ SolidTorus.boundaryInclusion) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(turn p.1, turn p.2), (hΨ.torusParam_eq p).symm⟩
  · rintro ⟨⟨w, z⟩, rfl⟩
    refine ⟨(turnLift w, turnLift z), ?_⟩
    rw [hΨ.torusParam_eq]
    simp

/-- **The frontier of the exterior is the torus.** -/
theorem frontier_exterior :
    frontier (solidMap Ψ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ = range (torusParam Ψ) := by
  rw [frontier_compl, hΨ.isSolidTorusNeighborhood.frontier_image, hΨ.range_torusParam]

/-- The framing of the boundary torus by `solidMap Ψ` is the parametrization `torusParam Ψ`. -/
theorem exteriorFrontierHomeomorph_turn (p : P) :
    (hΨ.isSolidTorusNeighborhood.exteriorFrontierHomeomorph (turn p.1, turn p.2) : Space) =
      torusParam Ψ p := by
  rw [IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply, hΨ.torusParam_eq]

theorem torusParam_mem_frontier (p : P) :
    torusParam Ψ p ∈ frontier (solidMap Ψ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ := by
  rw [hΨ.frontier_exterior]; exact mem_range_self p

end SolidTorusMap

/-! ## The reduced homology of space -/

theorem isZero_H₁_space :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.of Space)) :=
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ (TopCat.of Space) 1

theorem isZero_H₂_space :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj (TopCat.of Space)) :=
  isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ (TopCat.of Space) 2

end PlasmaLean.Fields.MagTorus
