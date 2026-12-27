/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorSolidTorus
public import PlasmaLean.Theory.Fields.ExteriorInnermost
public import PlasmaLean.Theory.Fields.ExteriorFieldLines
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.Topology.JordanCurve.Interval

/-!
# The homology class of the closed field lines

Let `T = ∂V` be the boundary of a smoothly embedded solid torus `V` (`SolidTorusMap Ψ`) and
`E = ℝ³ ∖ int V`. Following the manuscript (§1.2, display `cycles`), the meridian `μ` and the
preferred longitude `λ` generate the kernels of `H₁(T) → H₁(V)` and of `H₁(T) → H₁(E)`.

This file computes, for a closed curve on `T` lifted to the parameter plane, its class in
`H₁(T; ℤ)`: a loop `t ↦ torusParam Ψ (Γ t)` with `Γ 1 - Γ 0 = (k₁, k₂)` has the class of the
`(k₁, k₂)` curve of the framing of `T` by `Ψ` (`class_eq_torusCurveClass`). This uses Tau Ceti's
identification of the first homology of a lattice quotient with the lattice.

The kernels:

* `ker (H₁(T) → H₁(V))` is spanned by the meridian `(1, 0)` (`ker_inclTV`): the meridian bounds a
  disc in `V`, and a class `(p, q)` goes to `q` times the core.
* `ker (H₁(T) → H₁(E))` lies in the span of Tau Ceti's preferred longitude `(-n, 1)`, `n` the
  framing number (`ker_inclTE_le`), since `E` lies in the complement of the core.

The disc step (`disc_cases`): if a Jordan curve `γ` in a plane is mapped onto a loop on `T`, and
no point of its inside is mapped to `T`, then that loop is null-homologous in `V` or in `E`. The
inside is connected and misses the frontier `T` of `int V`; Schoenflies (via Carathéodory) makes
the filled hull a closed disc, so loops in it are null-homotopic.
-/

@[expose] public section

open Set Filter Topology Metric unitInterval
open scoped RealInnerProductSpace

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.TorusFlow TauCeti TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap singularHomologyMap_loopClass)

/-! ## Loops and null-homologous loops -/

/-- The loop given by a map of the unit interval with equal endpoints. -/
def loopI {X : Type*} [TopologicalSpace X] (f : I → X) (hf : Continuous f) (h : f 1 = f 0) :
    Path (f 0) (f 0) where
  toFun := f
  continuous_toFun := hf
  source' := rfl
  target' := h

@[simp] theorem loopI_apply {X : Type*} [TopologicalSpace X] (f : I → X) (hf : Continuous f)
    (h : f 1 = f 0) (t : I) : loopI f hf h t = f t := rfl

/-- In a simply connected space every loop is null-homologous. -/
theorem loopClass_eq_zero {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {x : X}
    (γ : Path x x) : loopClass ℤ (X := TopCat.of X) γ = 0 := by
  have h := SimplyConnectedSpace.paths_homotopic γ (Path.refl x)
  rw [← loopClass_refl ℤ (X := TopCat.of X) x]
  exact (loopClass_eq_iff (X := TopCat.of X) _ _).2
    (pathChain_sub_mem_boundaries₁_of_homotopy ℤ h.some)

/-- A loop that factors through a simply connected space is null-homologous. -/
theorem homology_loopClass_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (g : C(X, Y)) {x : X} (γ : Path x x) {y : Y} (ℓ : Path y y)
    (h : ∀ t, ℓ t = g (γ t)) :
    H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ (X := TopCat.of Y) ℓ) = 0 := by
  rw [loopClass_eq_of_apply_eq (X := TopCat.of Y) ℓ (γ.map g.continuous) h,
    ← singularHomologyMap_loopClass, loopClass_eq_zero, map_zero, map_zero]

/-! ## The integer lattice and the parameter torus -/

/-- The integer lattice `ℤ² ⊆ ℝ²` as an additive subgroup. -/
def lattice : AddSubgroup P where
  carrier := latt
  add_mem' := add_mem_latt
  zero_mem' := zero_mem_latt
  neg_mem' := neg_mem_latt

instance : DiscreteTopology lattice := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have : ({0} : Set lattice) = Subtype.val ⁻¹' ball (0 : P) 1 := by
    ext x
    simp only [mem_singleton_iff, mem_preimage, mem_ball_zero_iff]
    constructor
    · rintro rfl; simp
    · intro hx; exact Subtype.ext (latt_eq_zero x.property hx)
  rw [this]
  exact isOpen_ball.preimage continuous_subtypeVal

/-- The parameter torus `ℝ² / ℤ²`. -/
abbrev TorusQ : Type := AddAction.orbitRel.Quotient lattice P

/-- The projection `ℝ² → ℝ² / ℤ²`. -/
def tq (x : P) : TorusQ := _root_.Quotient.mk (AddAction.orbitRel lattice P) x

theorem continuous_tq : Continuous tq := continuous_quotient_mk'

theorem tq_eq {x y : P} (h : x - y ∈ latt) : tq x = tq y :=
  _root_.Quotient.sound ⟨⟨x - y, h⟩, by
    change (x - y) + y = x
    abel⟩

/-- **Loops with the same displacement.** After any map out of the parameter torus, two loops
lifting to paths with the same lattice displacement have the same class in `H₁`. -/
theorem loopClass_eq_of_lift {Y : Type} [TopologicalSpace Y] (h : C(TorusQ, Y)) {y y' : Y}
    (ℓ : Path y y) (ℓ' : Path y' y') (Γ Γ' : C(I, P)) (hd : Γ 1 - Γ 0 ∈ latt)
    (hd' : Γ 1 - Γ 0 = Γ' 1 - Γ' 0) (hℓ : ∀ t, ℓ t = h (tq (Γ t)))
    (hℓ' : ∀ t, ℓ' t = h (tq (Γ' t))) :
    H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ (X := TopCat.of Y) ℓ) =
      H₁AddEquivHomology ℤ (TopCat.of Y) (loopClass ℤ (X := TopCat.of Y) ℓ') := by
  have hd2 : Γ' 1 - Γ' 0 ∈ latt := hd' ▸ hd
  set γ := loopI (fun t => tq (Γ t)) (continuous_tq.comp Γ.continuous) (tq_eq hd)
  set γ' := loopI (fun t => tq (Γ' t)) (continuous_tq.comp Γ'.continuous) (tq_eq hd2)
  rw [loopClass_eq_of_apply_eq (X := TopCat.of Y) ℓ (γ.map h.continuous) hℓ,
    loopClass_eq_of_apply_eq (X := TopCat.of Y) ℓ' (γ'.map h.continuous) hℓ',
    ← singularHomologyMap_loopClass, ← singularHomologyMap_loopClass]
  congr 1
  apply lattice.orbitRelQuotientFirstHomologyEquiv.injective
  apply Subtype.ext
  rw [lattice.orbitRelQuotientFirstHomologyEquiv_loopClass γ Γ rfl,
    lattice.orbitRelQuotientFirstHomologyEquiv_loopClass γ' Γ' rfl, hd']

/-! ## The class of a curve on the boundary torus -/

variable {Ψ : ℂ × ℝ → Space}

/-- The open solid torus `int V`. -/
noncomputable abbrev openSolid (Ψ : ℂ × ℝ → Space) : Set Space :=
  solidMap Ψ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}

/-- The torus `T`, as the frontier of the exterior. -/
noncomputable abbrev Tset (Ψ : ℂ × ℝ → Space) : Set Space := frontier (openSolid Ψ)ᶜ

/-- The solid torus `V`. -/
noncomputable abbrev Vset (Ψ : ℂ × ℝ → Space) : Set Space := range (solidMap Ψ)

/-- The exterior `E = ℝ³ ∖ int V`. -/
noncomputable abbrev Eset (Ψ : ℂ × ℝ → Space) : Set Space := (openSolid Ψ)ᶜ

namespace SolidTorusMap

variable (hΨ : SolidTorusMap Ψ)
include hΨ

/-- The framing of `T` by the solid torus. -/
noncomputable abbrev frame : Circle × Circle ≃ₜ Tset Ψ :=
  hΨ.isSolidTorusNeighborhood.exteriorFrontierHomeomorph

/-- The framing number of the solid torus. -/
noncomputable abbrev framing : ℤ :=
  hΨ.isSolidTorusNeighborhood.framingNumber isZero_H₁_space isZero_H₂_space

/-- The parametrization of `T` descended to the parameter torus. -/
noncomputable def torusQMap : C(TorusQ, Tset Ψ) where
  toFun := _root_.Quotient.lift (fun x => (⟨torusParam Ψ x, hΨ.torusParam_mem_frontier x⟩ :
      Tset Ψ)) (by
    rintro x y ⟨g, hg⟩
    apply Subtype.ext
    change torusParam Ψ x = torusParam Ψ y
    rw [← hg]
    change torusParam Ψ ((g : P) + y) = torusParam Ψ y
    rw [add_comm]
    exact hΨ.periodic_torusParam y g g.property)
  continuous_toFun := Continuous.quotient_lift
    (Continuous.subtype_mk hΨ.contDiff_torusParam.continuous _) _

theorem torusQMap_tq (x : P) :
    (hΨ.torusQMap (tq x) : Space) = torusParam Ψ x := rfl

/-- **The class of a curve on `T`.** A loop on `T` lifting to a path in the parameter plane with
displacement `(k₁, k₂)` has the class of the `(k₁, k₂)` curve of the framing. -/
theorem class_eq_torusCurveClass {y : Tset Ψ} (ℓ : Path y y) (Γ : C(I, P)) {k₁ k₂ : ℤ}
    (hd : Γ 1 - Γ 0 = ((k₁ : ℝ), (k₂ : ℝ))) (hℓ : ∀ t, (ℓ t : Space) = torusParam Ψ (Γ t)) :
    H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ)) (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ) =
      FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ := by
  rw [FramedBoundaryTorus.torusCurveClass_def]
  refine loopClass_eq_of_lift hΨ.torusQMap ℓ _ Γ
    ⟨fun t => (t : ℝ) • ((k₁ : ℝ), (k₂ : ℝ)), by fun_prop⟩ ⟨k₁, k₂, hd⟩ (by simp [hd])
    (fun t => Subtype.ext (hℓ t)) (fun t => Subtype.ext ?_)
  change (hΨ.frame (torusCurve k₁ k₂ t) : Space) = torusParam Ψ ((t : ℝ) • ((k₁ : ℝ), (k₂ : ℝ)))
  rw [← hΨ.exteriorFrontierHomeomorph_turn, torusCurve_apply]
  congr 3 <;> simp [turn, mul_comm]

/-! ### The solid torus side -/

theorem T_subset_V : Tset Ψ ⊆ Vset Ψ := by
  intro x hx
  rw [Tset, openSolid, hΨ.frontier_exterior] at hx
  obtain ⟨p, rfl⟩ := hx
  exact ⟨_, (hΨ.torusParam_eq p).symm⟩

/-- The inclusion `T → V`. -/
noncomputable def inclTV : C(Tset Ψ, Vset Ψ) := ContinuousMap.inclusion hΨ.T_subset_V

/-- The projection of `V` to the core circle, as a map to `S¹ × S¹` with first factor `1`. -/
noncomputable def coreProj : C(Vset Ψ, Circle × Circle) where
  toFun v := (1, (hΨ.isEmbedding_solidMap.toHomeomorph.symm v).2)
  continuous_toFun := by fun_prop

theorem coreProj_solidMap (x : SolidTorus) :
    hΨ.coreProj ⟨solidMap Ψ x, mem_range_self x⟩ = (1, x.2) := by
  have : (⟨solidMap Ψ x, mem_range_self x⟩ : Vset Ψ) = hΨ.isEmbedding_solidMap.toHomeomorph x :=
    rfl
  simp only [coreProj, ContinuousMap.coe_mk, this, Homeomorph.symm_apply_apply]

/-- A class `(p, q)` of `T` goes to `q` times the core circle. -/
theorem coreProj_torusCurveClass (p q : ℤ) :
    singularHomologyMap ℤ 1 (hΨ.coreProj.comp hΨ.inclTV)
      (FramedBoundaryTorus.torusCurveClass hΨ.frame p q) = torusClass 0 q := by
  rw [FramedBoundaryTorus.torusCurveClass_def, singularHomologyMap_loopClass, torusClass_def]
  congr 1
  apply loopClass_eq_of_apply_eq
  intro t
  change hΨ.coreProj ⟨(hΨ.frame (torusCurve p q t) : Space), _⟩ = torusCurve 0 q t
  have h := IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply
    hΨ.isSolidTorusNeighborhood (torusCurve p q t)
  have : (⟨(hΨ.frame (torusCurve p q t) : Space), hΨ.T_subset_V (hΨ.frame _).property⟩ : Vset Ψ) =
      ⟨solidMap Ψ (SolidTorus.boundaryInclusion (torusCurve p q t)), mem_range_self _⟩ :=
    Subtype.ext h
  rw [this, coreProj_solidMap, SolidTorus.boundaryInclusion_snd]
  simp [torusCurve_apply]

/-- **The meridian bounds a disc in `V`.** -/
theorem inclTV_meridian :
    singularHomologyMap ℤ 1 hΨ.inclTV (FramedBoundaryTorus.torusCurveClass hΨ.frame 1 0) = 0 := by
  rw [FramedBoundaryTorus.torusCurveClass_def, singularHomologyMap_loopClass]
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let m : C(closedBall (0 : ℂ) 1, Vset Ψ) :=
    ⟨fun u => ⟨solidMap Ψ (u, 1), mem_range_self _⟩,
      (hΨ.continuous_solidMap.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let f : I → closedBall (0 : ℂ) 1 := fun t =>
    ⟨(Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
  have hf : Continuous f := by fun_prop
  have hf1 : f 1 = f 0 := Subtype.ext (by simp [f])
  refine homology_loopClass_eq_zero m (loopI f hf hf1) _ fun t => Subtype.ext ?_
  change (hΨ.frame (torusCurve 1 0 t) : Space) = solidMap Ψ (f t, 1)
  rw [IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply]
  congr 1
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [SolidTorus.coe_boundaryInclusion_fst]
    simp [f, torusCurve_apply]
  · rw [SolidTorus.boundaryInclusion_snd]
    simp [torusCurve_apply]

/-- `H₁(T) → H₁(V)`. -/
noncomputable def mapTV : hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.H →ₗ[ℤ]
    ((singularChains ℤ).obj (TopCat.of (Vset Ψ))).homology 1 :=
  singularHomologyMap ℤ 1 hΨ.inclTV

/-- **`ker (H₁(T) → H₁(V))` is spanned by the meridian.** -/
theorem ker_mapTV :
    LinearMap.ker hΨ.mapTV =
      Submodule.span ℤ {hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.basis 0} := by
  set T := hΨ.isSolidTorusNeighborhood.framedBoundaryTorus
  apply le_antisymm
  · intro x hx
    set p := (T.coord x).1
    set q := (T.coord x).2
    have hpq : x = FramedBoundaryTorus.torusCurveClass hΨ.frame p q :=
      T.coord.injective (by rw [FramedBoundaryTorus.coord_torusCurveClass])
    have hq : torusClass 0 q = 0 := by
      have h2 : singularHomologyMap ℤ 1 (hΨ.coreProj.comp hΨ.inclTV)
          (FramedBoundaryTorus.torusCurveClass hΨ.frame p q) =
          singularHomologyMap ℤ 1 hΨ.coreProj (hΨ.mapTV x) := by
        rw [hpq]
        exact ContinuousMap.singularHomologyMap_comp _ _ _
      rw [← hΨ.coreProj_torusCurveClass p q, h2, LinearMap.mem_ker.mp hx, map_zero]
    have hq0 : q = 0 := ((torusClass_eq_zero_iff 0 q).mp hq).2
    refine Submodule.mem_span_singleton.mpr ⟨p, T.coord.injective ?_⟩
    rw [LinearEquiv.map_smul, FramedBoundaryTorus.coord_basis_zero]
    exact Prod.ext (by simp [p]) (by simp only [Prod.smul_snd, smul_zero]; exact hq0.symm)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      FramedBoundaryTorus.ofHomeomorph_basis_zero]
    exact hΨ.inclTV_meridian

/-! ### The exterior side -/

theorem T_subset_E : Tset Ψ ⊆ Eset Ψ :=
  (hΨ.isSolidTorusNeighborhood.isOpen_image.isClosed_compl).frontier_subset

theorem E_subset_compl_core : Eset Ψ ⊆ (range (solidCore Ψ))ᶜ :=
  compl_subset_compl.mpr hΨ.isSolidTorusNeighborhood.range_subset_image

/-- The inclusion `T → E`. -/
noncomputable def inclTE : C(Tset Ψ, Eset Ψ) := ContinuousMap.inclusion hΨ.T_subset_E

/-- The inclusion `E → ℝ³ ∖ core`. -/
noncomputable def inclEC : C(Eset Ψ, ↥(range (solidCore Ψ))ᶜ) :=
  ContinuousMap.inclusion hΨ.E_subset_compl_core

/-- `H₁(T) → H₁(E)`. -/
noncomputable def mapTE : hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.H →ₗ[ℤ]
    ((singularChains ℤ).obj (TopCat.of (Eset Ψ))).homology 1 :=
  singularHomologyMap ℤ 1 hΨ.inclTE

theorem boundaryHomologyMap_eq (x : hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.H) :
    hΨ.isSolidTorusNeighborhood.boundaryHomologyMap x =
      singularHomologyMap ℤ 1 hΨ.inclEC (hΨ.mapTE x) :=
  calc hΨ.isSolidTorusNeighborhood.boundaryHomologyMap x
      = singularHomologyMap ℤ 1 (hΨ.inclEC.comp hΨ.inclTE) x := by
        rw [IsSolidTorusNeighborhood.boundaryHomologyMap_def]
        rfl
    _ = singularHomologyMap ℤ 1 hΨ.inclEC (hΨ.mapTE x) :=
      ContinuousMap.singularHomologyMap_comp _ _ _

/-- **`ker (H₁(T) → H₁(E))` lies in the span of the preferred longitude.** -/
theorem ker_mapTE_le :
    LinearMap.ker hΨ.mapTE ≤
      Submodule.span ℤ {(hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
        isZero_H₁_space isZero_H₂_space).basis 1} := by
  intro x hx
  rw [← hΨ.isSolidTorusNeighborhood.ker_boundaryHomologyMap isZero_H₁_space isZero_H₂_space,
    LinearMap.mem_ker, hΨ.boundaryHomologyMap_eq, LinearMap.mem_ker.mp hx, map_zero]

/-- A class `(p, q)` that dies in `E` satisfies `p + n q = 0`. -/
theorem mapTE_eq_zero {p q : ℤ}
    (h : hΨ.mapTE (FramedBoundaryTorus.torusCurveClass hΨ.frame p q) = 0) :
    p + hΨ.framing * q = 0 := by
  have := (hΨ.isSolidTorusNeighborhood.boundaryHomologyMap_eq_zero_iff isZero_H₁_space
    isZero_H₂_space (FramedBoundaryTorus.torusCurveClass hΨ.frame p q)).mp
    (by rw [hΨ.boundaryHomologyMap_eq, h, map_zero])
  simpa using this

/-! ### The disc step -/

/-- **A planar disc spanning a curve on `T` lies in `V` or in `E`.** Let `γ` be a closed curve in
the plane, injective on `[0, 1)`, mapped by `ι` onto a loop `ℓ` on `T`, and suppose that `ι` maps
no point of the inside of `γ` to `T`. Then `ℓ` is null-homologous in `V` or in `E`. -/
theorem disc_cases {γ : ℝ → ℂ} {ι : ℂ → Space} (hγ : Continuous γ) (hι : Continuous ι)
    (hcl : γ 1 = γ 0) (hinj : InjOn γ (Ico 0 1))
    (hout : ∀ z ∈ filledHull (γ '' Icc 0 1), z ∉ γ '' Icc 0 1 → ι z ∉ Tset Ψ)
    {y : Tset Ψ} (ℓ : Path y y) (hℓ : ∀ t : I, (ℓ t : Space) = ι (γ t)) :
    singularHomologyMap ℤ 1 hΨ.inclTV
        (H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ))
          (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ)) = 0 ∨
      singularHomologyMap ℤ 1 hΨ.inclTE
        (H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ))
          (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ)) = 0 := by
  set C := γ '' Icc 0 1
  have hJ : IsJordanCurve C := isJordanCurve_image_Icc zero_lt_one hγ.continuousOn hcl.symm hinj
  have : SimplyConnectedSpace (filledHull C) := by
    obtain ⟨p, hp⟩ := hJ.isConnected_filledHull_sdiff.nonempty
    obtain ⟨-, -, -, -, -, -, eB, -⟩ := hJ.exists_homeomorph_closedBall_filledHull hp
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have := eB.symm.contractibleSpace
    infer_instance
  have hγC : ∀ t : I, γ t ∈ filledHull C := fun t =>
    subset_filledHull ⟨t, t.property, rfl⟩
  let f : I → filledHull C := fun t => ⟨γ t, hγC t⟩
  have hf : Continuous f := (hγ.comp continuous_subtypeVal).subtype_mk _
  have hf1 : f 1 = f 0 := Subtype.ext (by simpa [f] using hcl)
  set U := openSolid Ψ
  have hUo : IsOpen U := hΨ.isSolidTorusNeighborhood.isOpen_image
  have hfr : frontier U = Tset Ψ := by rw [Tset, frontier_compl]
  have hιC : ∀ z ∈ C, ι z ∈ Tset Ψ := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1, hcl]
      have := hℓ 0
      simp only [Set.Icc.coe_zero] at this
      rw [← this]; exact (ℓ 0).property
    · have := hℓ ⟨s, hs.1, hs.2⟩
      rw [← this]; exact (ℓ _).property
  set S := ι '' (filledHull C \ C)
  have hS : IsPreconnected S := hJ.isConnected_filledHull_sdiff.isPreconnected.image ι
    hι.continuousOn
  have hcover : S ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hU : ι z ∈ U
    · exact Or.inl hU
    · refine Or.inr fun hcl' => hout z hz.1 hz.2 ?_
      rw [← hfr, frontier, hUo.interior_eq]
      exact ⟨hcl', hU⟩
  rcases hS.subset_or_subset hUo isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.mpr subset_closure) hcover with hSU | hSE
  · left
    have hV : ∀ z ∈ filledHull C, ι z ∈ Vset Ψ := fun z hz => by
      by_cases hzC : z ∈ C
      · exact hΨ.T_subset_V (hιC z hzC)
      · obtain ⟨x, -, hx⟩ := hSU ⟨z, ⟨hz, hzC⟩, rfl⟩
        exact ⟨x, hx⟩
    let j : C(filledHull C, Vset Ψ) := ⟨fun z => ⟨ι z, hV z z.property⟩, by fun_prop⟩
    rw [singularHomologyMap_loopClass]
    exact homology_loopClass_eq_zero j (loopI f hf hf1) _ fun t => Subtype.ext (hℓ t)
  · right
    have hE : ∀ z ∈ filledHull C, ι z ∈ Eset Ψ := fun z hz => by
      by_cases hzC : z ∈ C
      · exact hΨ.T_subset_E (hιC z hzC)
      · exact fun hU => hSE ⟨z, ⟨hz, hzC⟩, rfl⟩ (subset_closure hU)
    let j : C(filledHull C, Eset Ψ) := ⟨fun z => ⟨ι z, hE z z.property⟩, by fun_prop⟩
    rw [singularHomologyMap_loopClass]
    exact homology_loopClass_eq_zero j (loopI f hf hf1) _ fun t => Subtype.ext (hℓ t)

end SolidTorusMap

end PlasmaLean.Fields.MagTorus
