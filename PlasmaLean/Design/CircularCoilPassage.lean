/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilDetection
public import PlasmaLean.Design.CircularCoilDuality
public import PlasmaLean.Design.CircularCoilLayer

/-! # Conditional passage from a pressure sheet to disjoint finite sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory

variable {T X H Y : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The source labels Z parametrize dipoles. The layer integral uses a signed
density against a positive measure. Shape regularity, the Neumann identities,
the physical pairings and the dipole approximation remain analytic inputs. -/
theorem sheet_to_sources {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {F : X × H → Y} {h h₀ : H} {L : X →L[ℝ] Y} {D : H →L[ℝ] Y}
    {A : Set (Source H)} {k : Z → H} {p : Z → T} {a : Z → ℝ}
    {c : T} {Λ : T → T →L[ℝ] ℝ} {R : T →L[ℝ] Y} {ω : ℝ} {m : H}
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = h₀ + ∫ z, a z • k z ∂μ)
    (period : h₀ ∈ Submodule.span ℝ (incident A))
    (dip : ∀ z, k z ∈ closure (Submodule.span ℝ (incident A) : Set H))
    (pos : ∀ v, 0 ≤ Λ v v)
    (trace : ∀ q : T →L[ℝ] ℝ, q c = 0 → (∀ z, q (p z) = 0) →
      ∃ n : T, 0 ≤ q n ∧ (q n = 0 → q = 0) ∧ q + Λ n = 0)
    (rc : R c = 0) (rp : ∀ z, R (p z) = D (k z))
    (irr : Irrational ω) (data : PressurePairing L R (D m) ω)
    (mer : m ∈ incident A)
    {W : Set (X × H)} (nw : W ∈ 𝓝 ((0 : X),h)) : FiniteSolution F A W := by
  have approx := layer_approx period layer (Filter.Eventually.of_forall fun z =>
    (Submodule.span ℝ (incident A)).topologicalClosure.smul_mem (a z) (dip z))
  have dense := dipole_density (P := range p) (c := c) pos
    (fun q hc hq => trace q hc (fun z => hq (p z) (mem_range_self z)))
  let V := (Submodule.span ℝ (D '' incident A)).topologicalClosure
  have inc : Submodule.span ℝ (incident A) ≤ V.comap D.toLinearMap := by
    apply Submodule.span_le.mpr
    exact fun x hx => subset_closure (Submodule.subset_span (mem_image_of_mem D hx))
  have cl : IsClosed (D ⁻¹' (V : Set Y)) :=
    (Submodule.isClosed_topologicalClosure _).preimage D.continuous
  have resp : ∀ y ∈ range p, R y ∈ closure (Submodule.span ℝ (D '' incident A) : Set Y) := by
    rintro _ ⟨z,rfl⟩
    rw [rp]
    exact closure_minimal (show (Submodule.span ℝ (incident A) : Set H) ⊆
      D ⁻¹' (V : Set Y) from inc) cl (dip z)
  exact finite_solution hf base df fred
    (detect irr data (response_closure dense rc resp)
      (subset_closure (Submodule.subset_span (mem_image_of_mem D mer)))) approx nw

end PlasmaLean.Circular.CoilControl
