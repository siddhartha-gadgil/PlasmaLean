/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoreCell
public import PlasmaLean.Design.CircularThermalExit
public import PlasmaLean.Design.CircularConfinedConstruction

/-! # Full Lorentz first-exit estimates for the constructed vacuum stellarator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open PhaseData Contract Forms Fields Liouville

variable {p : Poly}

private theorem smooth_for_exit {x : Euclid3} (hx : x ∈ domain) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (target p) x := by
  have hr : ContDiff ℝ n r2 := by unfold r2; fun_prop
  have hw : ContDiffAt ℝ n winv x := hr.contDiffAt.inv (show 0 < r2 x from hx).ne'
  have cx (i : Fin 3) : ContDiffAt ℝ n (fun y : Euclid3 => y i) x :=
    (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff.contDiffAt
  have ht : ContDiffAt ℝ n toroidal x := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact (cx 1).neg.mul hw
    · exact (cx 0).mul hw
    · exact contDiffAt_const
  exact (contDiffAt_const.smul ht).add (field_regular p n).contDiffAt

theorem nested_exit {R z V u : ℝ → ℝ → ℝ} {a b ε ι κ : ℝ}
    (n : NestedCores (target p) R z V u a b ε)
    (i : IrrationalTorus p R z ι) (o : IrrationalTorus p V u κ) :
    ThermalExit (target p) (core R z) ∧ ThermalExit (target p) (shell R z V u) := by
  have fi : FieldTorus (target p) R z ι := by simpa using i.2.1 1 one_pos
  have fo : FieldTorus (target p) V u κ := by simpa using o.2.1 1 one_pos
  obtain ⟨r,s,hi,hs,ne,eq⟩ := nested_cells n i.2.2.2.2.1 o.2.2.2.2.1 fi fo
  have hw : IsOpen domain := isOpen_lt continuous_const (by unfold r2; fun_prop)
  have hb : ContDiffOn ℝ 1 (target p) domain :=
    fun _ hx => (smooth_for_exit hx 1).contDiffWithinAt
  have inner : core R z ∪ range (torusMap R z) ⊆ closure (core V u) :=
    (union_subset (subset_closure.trans n.closure_inside) n.surface_inside).trans subset_closure
  have outer : shell R z V u ∪ (range (torusMap R z) ∪ range (torusMap V u)) ⊆
      closure (core V u) := by
    rw [eq]
    exact union_subset (fun _ h => Or.inl h.1)
      (union_subset (fun _ h => Or.inl (n.surface_inside h)) subset_union_right)
  have compact {U S : Set Space} {f : Space → ℝ} (c : Boundary.Cell (target p) U S f)
      (sub : U ∪ S ⊆ closure (core V u)) : IsCompact (U ∪ S) := by
    apply n.outer.compact.of_isClosed_subset _ sub
    rw [← show {x | 0 ≤ f x} = U ∪ S from Set.ext c.closed_side]
    exact isClosed_le continuous_const c.smooth.continuous
  exact ⟨thermal_exit hi n.inner.connected.nonempty (compact hi inner)
    hw (inner.trans n.outer.regular) hb,
    thermal_exit hs ne (compact hs outer) hw (outer.trans n.outer.regular) hb⟩

/-- The geometry and polynomial field are selected before charge-to-mass
ratio, inverse temperature, field multiplier and observation horizon. -/
theorem maxwellian_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (U v V u : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ 0 < a ∧
      IrrationalTorus p U v ι ∧ IrrationalTorus p V u κ ∧
      NoRescaling p U v ∧ NoRescaling p V u ∧
      IsLeast (range (torusRadius U v)) a ∧ IsLeast (range (torusRadius V u)) b ∧
      (∀ x, torusRadius U v x < b/2) ∧ (∀ x, torusRadius V u x < ε) ∧
      Disjoint (range (torusMap U v)) (range (torusMap V u)) ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) U v V u a b ε) ∧
      ThermalExit (target p) (core U v) ∧ ThermalExit (target p) (shell U v V u) ∧
      ∀ m₁ m₂ α β M : ℝ, 0 < m₁ → 0 < m₂ → α ∈ Ioo 0 1 → β ∈ Ioo 0 1 → 0 < M →
        let r := α*a
        let w := β*r
        ∃ R d : ℝ, 0 < R ∧ 0 < d ∧ d < centralPitch θ ∧
        ∀ R' d' : ℝ, 0 < R' → R' ≤ R → 0 < d' → d' ≤ d →
          ∀ e₀ e₁ : ℝ, 0 < e₀ → e₀ < e₁ → e₁ ≤ M →
            ∃ P : ℝ, 0 < P ∧
            ∀ q₁ q₂ T₁ T₂ : ℝ, q₁ ≠ 0 → q₂ ≠ 0 → 0 < T₁ → 0 < T₂ → ∀ N : ℕ, 0 < N →
              let t := N*P
              ∀ᶠ L : ℝ in atTop,
                VacuumField domain (L • target p) ∧
                (∀ μ₀ φ ψ : ℝ, 0 < μ₀ → EmbeddedCurrentFreeTransform μ₀ (L • target p)
                  {⟨U,v,ι,φ⟩,⟨V,u,κ,ψ⟩} 0 (1/3)) ∧
                CoreBand (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) U v ∧
                CoreBand (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) U v ∧
                PairAt p θ m₁ m₂ q₁ q₂ T₁ T₂ r t R' d' e₀ e₁ L ∧
                BounceCap (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) P w ∧
                BounceCap (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) P w ∧
                WidthBound (windowSpec p θ L m₁ q₁ T₁ r t R' d' e₀ e₁) (L • target p) w ∧
                WidthBound (windowSpec p θ L m₂ q₂ T₂ r t R' d' e₀ e₁) (L • target p) w := by
  obtain ⟨p,θ,a,b,ι,κ,U,v,V,u,hh,hp,ap,i,o,ni,no,am,bm,lo,hi,disj,n,pair⟩ :=
    confined_construction ε he small
  have h : NestedCores (target p) U v V u a b ε := by simpa using n 1 one_pos
  obtain ⟨c,s⟩ := nested_exit h i o
  exact ⟨p,θ,a,b,ι,κ,U,v,V,u,hh,hp,ap,i,o,ni,no,am,bm,lo,hi,disj,n,c,s,pair⟩

end PlasmaLean.Circular.Construction.Flow
