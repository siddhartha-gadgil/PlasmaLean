/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorTorusClass
public import PlasmaLean.Theory.Fields.ExteriorWinding
public import PlasmaLean.Theory.Fields.ExteriorMeridian

/-!
# Field lines on a magnetic torus: the classification (Theorem 1.2)

This is Theorem 1.2 ("Field lines on a torus") of the illustrated exterior-rigidity manuscript
(Gadgil–Pingali, `sources/ExteriorRigidity-illustrated.tex`), for a field `B` with a rotation
symmetry about the line `c + ℝ a` (`RotationSymmetry`, the conclusion of Theorem 1.1), and a
magnetic torus `T = ∂V` bounding a smoothly embedded solid torus `V` (`SolidTorusMap Ψ`),
parametrized by `torusParam Ψ`.

`MagneticTorus.torus_classification`: there are integers `(k₁, k₂)` such that

* every field line on `T` is closed, lifts to the parameter plane with displacement `(k₁, k₂)`
  over one period, and represents the class `(k₁, k₂)` of the framing of `T` by `Ψ` in
  `H₁(T; ℤ)`;
* either the class is `±μ`: `(k₁, k₂) = (±1, 0)`, the class generates
  `ker (H₁(T) → H₁(V))`, and the rotational transform is undefined;
* or the class is `±λ`: `(k₁, k₂) = ±(-n, 1)` with `n` the framing number of `Ψ`, the class is
  `±` Tau Ceti's preferred longitude, generates `ker (H₁(T) → H₁(E))`, and the rotational
  transform in the coordinates of the basis `(μ, λ)` is `0`;
* if `V ⊂ D`, only the second case occurs: `k₂ ≠ 0`, since the circulation of `B` around a
  meridian disc vanishes (`SolidTorusMap.primitive_add_int_meridian`) while it grows linearly
  along a field line.

The proof follows the manuscript: an innermost closed line in a plane through the axis
(`MagneticTorus.exists_innermost`) bounds a planar disc lying in `V` or in `E`
(`SolidTorusMap.disc_cases`), so its class dies in `V` or in `E`; the class is primitive
(`TorusFlow.primitive_class`), and the kernels are computed in `ExteriorTorusClass`. All lines
have the same class since they share the common period (`MagneticTorus.orbit_class`).
-/

@[expose] public section

open Set Filter Topology Metric unitInterval
open scoped RealInnerProductSpace

namespace PlasmaLean.Fields.MagTorus

open PlasmaLean.Vacuum PlasmaLean.Fields PlasmaLean.Fields.TorusFlow TauCeti TauCeti.HurewiczOne
open ContinuousMap (singularHomologyMap singularHomologyMap_loopClass)

variable {D : Set Space} {B : Space → Space} {a c : Space} {Ψ : ℂ × ℝ → Space}

/-- `span {±x} = span {x}`. -/
theorem span_eq_of_eq_or_neg {M : Type*} [AddCommGroup M] [Module ℤ M] {x y : M}
    (h : y = x ∨ y = -x) : Submodule.span ℤ {y} = Submodule.span ℤ {x} := by
  rcases h with rfl | rfl
  · rfl
  · rw [← Set.neg_singleton, Submodule.span_neg]

/-- The conclusion of Theorem 1.2 for the magnetic torus parametrized by `torusParam Ψ`
(`MagneticTorus.torus_classification` states it explicitly). -/
def TorusLinesClassified (hΨ : SolidTorusMap Ψ) (D : Set Space) (B : Space → Space) : Prop :=
    ∃ k₁ k₂ : ℤ,
      (((k₁ = 1 ∨ k₁ = -1) ∧ k₂ = 0 ∧
          (FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.basis 0 ∨
            FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              -hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.basis 0) ∧
          LinearMap.ker hΨ.mapTV =
            Submodule.span ℤ {FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂}) ∨
        ((k₂ = 1 ∨ k₂ = -1) ∧ k₁ = -(hΨ.framing * k₂) ∧
          (FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              (hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
                isZero_H₁_space isZero_H₂_space).basis 1 ∨
            FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              -(hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
                isZero_H₁_space isZero_H₂_space).basis 1) ∧
          LinearMap.ker hΨ.mapTE =
            Submodule.span ℤ {FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂})) ∧
      (range (solidMap Ψ) ⊆ D → k₂ ≠ 0) ∧
      ∀ p, ∃ τ > 0, ∃ δ : ℝ → Space, δ 0 = torusParam Ψ p ∧
        (∀ u, HasDerivAt δ (B (δ u)) u) ∧ Function.Periodic δ τ ∧
        (∀ u, δ u = δ 0 ↔ ∃ n : ℤ, u = n * τ) ∧
        (∀ γ : ℝ → Space, γ 0 = torusParam Ψ p →
          (∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) → γ = δ) ∧
        ∃ L : ℝ → P, Continuous L ∧ L 0 = 0 ∧ (∀ u, δ u = torusParam Ψ (p + L u)) ∧
          (∀ u, L (u + τ) = L u + ((k₁ : ℝ), (k₂ : ℝ))) ∧
          (∀ {y : Tset Ψ} (ℓ : Path y y), (∀ t : I, (ℓ t : Space) = δ (τ * t)) →
            H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ)) (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ) =
              FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂) ∧
          (k₂ = 0 → ∀ ι, ¬ HasTransform L ι) ∧
          (k₁ + hΨ.framing * k₂ = 0 → HasTransform (shear (hΨ.framing : ℝ) L) 0)

/-- **Theorem 1.2: the classification of the field lines on a magnetic torus.** -/
theorem MagneticTorus.torus_classification (hΨ : SolidTorusMap Ψ)
    (hT : MagneticTorus D B (torusParam Ψ)) (hR : RotationSymmetry D B a c) :
    ∃ k₁ k₂ : ℤ,
      (((k₁ = 1 ∨ k₁ = -1) ∧ k₂ = 0 ∧
          (FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.basis 0 ∨
            FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              -hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.basis 0) ∧
          LinearMap.ker hΨ.mapTV =
            Submodule.span ℤ {FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂}) ∨
        ((k₂ = 1 ∨ k₂ = -1) ∧ k₁ = -(hΨ.framing * k₂) ∧
          (FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              (hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
                isZero_H₁_space isZero_H₂_space).basis 1 ∨
            FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂ =
              -(hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
                isZero_H₁_space isZero_H₂_space).basis 1) ∧
          LinearMap.ker hΨ.mapTE =
            Submodule.span ℤ {FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂})) ∧
      (range (solidMap Ψ) ⊆ D → k₂ ≠ 0) ∧
      ∀ p, ∃ τ > 0, ∃ δ : ℝ → Space, δ 0 = torusParam Ψ p ∧
        (∀ u, HasDerivAt δ (B (δ u)) u) ∧ Function.Periodic δ τ ∧
        (∀ u, δ u = δ 0 ↔ ∃ n : ℤ, u = n * τ) ∧
        (∀ γ : ℝ → Space, γ 0 = torusParam Ψ p →
          (∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) → γ = δ) ∧
        ∃ L : ℝ → P, Continuous L ∧ L 0 = 0 ∧ (∀ u, δ u = torusParam Ψ (p + L u)) ∧
          (∀ u, L (u + τ) = L u + ((k₁ : ℝ), (k₂ : ℝ))) ∧
          (∀ {y : Tset Ψ} (ℓ : Path y y), (∀ t : I, (ℓ t : Space) = δ (τ * t)) →
            H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ)) (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ) =
              FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂) ∧
          (k₂ = 0 → ∀ ι, ¬ HasTransform L ι) ∧
          (k₁ + hΨ.framing * k₂ = 0 → HasTransform (shear (hΨ.framing : ℝ) L) 0) := by
  set F := torusParam Ψ
  set hV := hT.pField hR.vac
  obtain ⟨A, hA, hfix⟩ := hT.common_period_torus hR hV
  have hall : ∀ p, p ∈ Fix hV A := fun p => (hfix A p).2 ⟨1, by simp⟩
  obtain ⟨k, hk, hk0, hkA⟩ := hT.orbit_class hR hV hA hall
  obtain ⟨k₁, k₂, rfl⟩ := id hk
  set n := hΨ.framing
  set T := hΨ.isSolidTorusNeighborhood.framedBoundaryTorus
  set cls := FramedBoundaryTorus.torusCurveClass hΨ.frame k₁ k₂
  have hmem : ∀ x, F x ∈ Tset Ψ := hΨ.torusParam_mem_frontier
  have hrange : Tset Ψ = range F := hΨ.frontier_exterior
  -- the class of a loop running once around a line
  have hclass : ∀ (Γ : C(I, P)), Γ 1 - Γ 0 = ((k₁ : ℝ), (k₂ : ℝ)) → ∀ {y : Tset Ψ}
      (ℓ : Path y y), (∀ t, (ℓ t : Space) = F (Γ t)) →
      H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ)) (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ) = cls :=
    fun Γ hΓ _ ℓ hℓ => hΨ.class_eq_torusCurveClass ℓ Γ hΓ hℓ
  -- the innermost line
  obtain ⟨p₀, ι, γ, hι, hγ, hcl, hinj, hιγ, hout⟩ :=
    hT.exists_innermost hR (hV := hV) hA hk hkA hfix
  set Γ₀ : C(I, P) := ⟨fun t => flow hV (A * t) p₀,
    (continuous_flow_time hV p₀).comp (continuous_const.mul continuous_subtypeVal)⟩
  have hΓ₀ : Γ₀ 1 - Γ₀ 0 = ((k₁ : ℝ), (k₂ : ℝ)) := by
    simp [Γ₀, hkA]
  have hf1 : (fun t : I => (⟨F (Γ₀ t), hmem _⟩ : Tset Ψ)) 1 =
      (fun t : I => (⟨F (Γ₀ t), hmem _⟩ : Tset Ψ)) 0 := by
    apply Subtype.ext
    change F (Γ₀ 1) = F (Γ₀ 0)
    rw [← sub_add_cancel (Γ₀ 1) (Γ₀ 0), hΓ₀, add_comm]
    exact hT.periodic _ _ hk
  set ℓ₀ := loopI (fun t : I => (⟨F (Γ₀ t), hmem _⟩ : Tset Ψ))
    ((hT.continuous.comp Γ₀.continuous).subtype_mk _) hf1
  have hcls₀ := hclass Γ₀ hΓ₀ ℓ₀ fun t => rfl
  have hcases := hΨ.disc_cases hγ hι hcl hinj
    (fun z hz hzC hT' => by
      rw [hrange] at hT'
      obtain ⟨q, hq⟩ := hT'
      exact hout q z hz hzC hq.symm)
    ℓ₀ (fun t => (hιγ t).symm)
  have hkA' : ∀ p, flow hV A p = p + ((k₁ : ℝ), (k₂ : ℝ)) := hkA
  refine ⟨k₁, k₂, ?_, fun hVD hk2 => ?_, fun p => ?_⟩
  · rcases hcases with h0 | h0
    · -- the class dies in `V`
      have hV0 : hΨ.mapTV cls = 0 := by rw [← hcls₀]; exact h0
      have hq : torusClass 0 k₂ = 0 := by
        have h2 : singularHomologyMap ℤ 1 (hΨ.coreProj.comp hΨ.inclTV) cls =
            singularHomologyMap ℤ 1 hΨ.coreProj (hΨ.mapTV cls) :=
          ContinuousMap.singularHomologyMap_comp _ _ _
        rw [← hΨ.coreProj_torusCurveClass k₁ k₂, h2, hV0, map_zero]
      have hk2 : k₂ = 0 := ((torusClass_eq_zero_iff 0 k₂).mp hq).2
      subst hk2
      have hprim := primitive_class hV hA hk hk0 hkA hfix (k' := ((1 : ℝ), (0 : ℝ)))
        ⟨1, 0, by simp⟩ (m := k₁) (by ext <;> simp)
      have hmu : cls = T.basis 0 ∨ cls = -T.basis 0 := by
        rcases hprim with rfl | rfl
        · left
          apply T.coord.injective
          rw [FramedBoundaryTorus.coord_basis_zero, FramedBoundaryTorus.coord_torusCurveClass]
        · right
          apply T.coord.injective
          rw [map_neg, FramedBoundaryTorus.coord_basis_zero,
            FramedBoundaryTorus.coord_torusCurveClass]
          simp
      refine Or.inl ⟨hprim, rfl, hmu, ?_⟩
      rw [hΨ.ker_mapTV, span_eq_of_eq_or_neg hmu]
    · -- the class dies in `E`
      have hE0 : hΨ.mapTE cls = 0 := by rw [← hcls₀]; exact h0
      have hrel := hΨ.mapTE_eq_zero hE0
      have hk1 : k₁ = -(n * k₂) := by linarith
      subst hk1
      have hprim := primitive_class hV hA hk hk0 hkA hfix
        (k' := ((-n : ℤ) : ℝ) • (1, 0) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)))
        ⟨-n, 1, by ext <;> simp⟩ (m := k₂) (by ext <;> simp; ring)
      have hlamc : T.coord ((hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
          isZero_H₁_space isZero_H₂_space).basis 1) = (-n, 1) := by
        rw [IsSolidTorusNeighborhood.preferredFramedBoundaryTorus_basis_one, map_sub,
          map_zsmul, FramedBoundaryTorus.coord_basis_zero, FramedBoundaryTorus.coord_basis_one]
        ext <;> simp [n]
      set lam := (hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus
          isZero_H₁_space isZero_H₂_space).basis 1
      have hlam : cls = lam ∨ cls = -lam := by
        rcases hprim with rfl | rfl
        · left
          apply T.coord.injective
          rw [hlamc, FramedBoundaryTorus.coord_torusCurveClass]
          simp
        · right
          apply T.coord.injective
          rw [map_neg, hlamc, FramedBoundaryTorus.coord_torusCurveClass]
          simp
      refine Or.inr ⟨hprim, rfl, hlam, le_antisymm ?_ ?_⟩
      · refine (hΨ.ker_mapTE_le).trans (le_of_eq ?_)
        exact (span_eq_of_eq_or_neg hlam).symm
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
        exact hE0
  · -- inside `D`, the circulation around a meridian vanishes, so a line cannot be a meridian
    obtain ⟨U, hU⟩ := hT.exists_U hR
    have h1 := add_of_fderiv_eq_one hV hU (hT.betaT_wX) 0 A
    have h2 := hΨ.primitive_add_int_meridian hR hVD hU 0 k₁
    rw [hkA', hk2] at h1
    push_cast at h1
    linarith
  · obtain ⟨τ, hτ, δ, hδ0, hδ, -, hper, hret, ⟨L, hL, hL0, hδL, hLτ⟩, huniq⟩ :=
      field_line_of_period hT hR hA hfix hk hkA' p
    refine ⟨τ, hτ, δ, hδ0, hδ, hper, hret, huniq, L, hL, hL0, hδL, hLτ, ?_, ?_, ?_⟩
    · intro y ℓ hℓ
      refine hclass ⟨fun t => p + L (τ * t), by fun_prop⟩ ?_ ℓ fun t => ?_
      · change p + L (τ * 1) - (p + L (τ * 0)) = _
        rw [mul_one, mul_zero, hL0, add_zero, ← zero_add τ, hLτ, hL0, zero_add]
        abel
      · rw [hℓ t, hδL]
        rfl
    · intro hk2 ι hι'
      rw [hasTransform_iff_of_periodic hτ hL hLτ] at hι'
      exact hι'.1 (by simp [hk2])
    · intro hrel
      have hshear : ∀ u, shear (n : ℝ) L (u + τ) = shear (n : ℝ) L u + (0, (k₂ : ℝ)) := by
        intro u
        have h1 : (k₁ : ℝ) + n * k₂ = 0 := by exact_mod_cast hrel
        simp only [shear, hLτ, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
        ext <;> simp only [add_zero]
        linear_combination h1
      have hsc : Continuous (shear (n : ℝ) L) := by
        unfold shear; fun_prop
      rw [hasTransform_iff_of_periodic hτ hsc hshear]
      refine ⟨?_, by simp⟩
      intro hk20
      have hk20' : k₂ = 0 := by simpa using hk20
      subst hk20'
      apply hk0
      have : k₁ = 0 := by simpa using hrel
      simp [this]

/-- Theorem 1.2 in the packaged form `TorusLinesClassified`. -/
theorem MagneticTorus.torusLinesClassified (hΨ : SolidTorusMap Ψ)
    (hT : MagneticTorus D B (torusParam Ψ)) (hR : RotationSymmetry D B a c) :
    TorusLinesClassified hΨ D B :=
  hT.torus_classification hΨ hR

/-- **The obstruction behind Corollary 4.1.** Under a rotation symmetry, a field line on the
magnetic torus that returns to its start at a time `τ > 0` (once or several times around)
traces a closed curve whose class has coordinates `(p, q)` in Tau Ceti's preferred basis
`(μ, λ)` of `H₁(T; ℤ)` with `p = 0` or `q = 0`. -/
theorem MagneticTorus.preferred_coord_eq_zero (hΨ : SolidTorusMap Ψ)
    (hT : MagneticTorus D B (torusParam Ψ)) (hR : RotationSymmetry D B a c) {x : P} {τ : ℝ}
    (hτ : 0 < τ) {δ : ℝ → Space} (hδ0 : δ 0 = torusParam Ψ x)
    (hδ : ∀ u, HasDerivAt δ (B (δ u)) u ∧ δ u ∈ D) (hret : δ τ = δ 0) {y : Tset Ψ}
    (ℓ : Path y y) (hℓ : ∀ t : I, (ℓ t : Space) = δ (τ * t)) :
    ((hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus isZero_H₁_space
        isZero_H₂_space).coord
      (H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ))
        (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ))).1 = 0 ∨
    ((hΨ.isSolidTorusNeighborhood.preferredFramedBoundaryTorus isZero_H₁_space
        isZero_H₂_space).coord
      (H₁AddEquivHomology ℤ (TopCat.of (Tset Ψ))
        (loopClass ℤ (X := TopCat.of (Tset Ψ)) ℓ))).2 = 0 := by
  obtain ⟨k₁, k₂, hcase, -, hlines⟩ := hT.torus_classification hΨ hR
  obtain ⟨τ₀, hτ₀, δ₀, hδ₀0, -, -, hret₀, huniq, L, hL, hL0, hδL, hLτ, -, -, -⟩ := hlines x
  have hδe : δ = δ₀ := huniq δ hδ0 hδ
  subst hδe
  -- the return time is a positive multiple of the period
  obtain ⟨n, hn⟩ := (hret₀ τ).1 hret
  have hn0 : 0 ≤ n := by
    by_contra h
    have : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    nlinarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
  have hLm : ∀ (j : ℕ) (u : ℝ),
      L (u + j * τ₀) = L u + (((j * k₁ : ℤ) : ℝ), ((j * k₂ : ℤ) : ℝ)) := by
    intro j
    induction j with
    | zero => intro u; ext <;> simp
    | succ j ih =>
      intro u
      rw [show u + ((j + 1 : ℕ) : ℝ) * τ₀ = u + j * τ₀ + τ₀ by push_cast; ring, hLτ, ih]
      ext <;> simp <;> ring
  set Γ : C(I, P) := ⟨fun t => x + L (τ * t), by fun_prop⟩
  have hd : Γ 1 - Γ 0 = (((m * k₁ : ℤ) : ℝ), ((m * k₂ : ℤ) : ℝ)) := by
    change x + L (τ * 1) - (x + L (τ * 0)) = _
    rw [mul_one, mul_zero, hn, ← zero_add ((((m : ℤ) : ℝ)) * τ₀), Int.cast_natCast, hLm, hL0]
    abel
  have hc := hΨ.class_eq_torusCurveClass ℓ Γ hd fun t => by rw [hℓ t, hδL]; rfl
  rw [hc]
  change ((hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.shiftLongitude _).coord _).1 = 0 ∨
    ((hΨ.isSolidTorusNeighborhood.framedBoundaryTorus.shiftLongitude _).coord _).2 = 0
  rw [FramedBoundaryTorus.coord_shiftLongitude, FramedBoundaryTorus.coord_torusCurveClass]
  rcases hcase with ⟨-, hk2, -⟩ | ⟨-, hk1, -⟩
  · right
    simp [hk2]
  · left
    simp only [SolidTorusMap.framing] at hk1
    rw [hk1]
    ring

/-- **A magnetic torus from the hypotheses of Theorem 1.2.** If `T = ∂V` lies in `D`, `B` is
nowhere zero on `T` and tangent to it (in the span of the two partial derivatives of the
parametrization), then `torusParam Ψ` is a magnetic torus. -/
theorem SolidTorusMap.magneticTorus (hΨ : SolidTorusMap Ψ) (hTD : Tset Ψ ⊆ D)
    (hne : ∀ z ∈ Tset Ψ, B z ≠ 0)
    (htan : ∀ p, ∃ α β : ℝ,
      B (torusParam Ψ p) = α • e1 (torusParam Ψ) p + β • e2 (torusParam Ψ) p) :
    MagneticTorus D B (torusParam Ψ) where
  contDiff := hΨ.contDiff_torusParam
  periodic := hΨ.periodic_torusParam
  inj := hΨ.inj_torusParam
  immersion := hΨ.immersion_torusParam
  mem p := hTD (hΨ.torusParam_mem_frontier p)
  tangent := htan
  ne_zero p := hne _ (hΨ.torusParam_mem_frontier p)

end PlasmaLean.Fields.MagTorus
