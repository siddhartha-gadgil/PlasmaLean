/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireRealization
public import PlasmaLean.Design.CircularMeridianFilaments

/-! # Positive thickness for the corrected external coils -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {T X Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A single choice of centre lines, currents and shape works at every
sufficiently small positive thickness, with unchanged pressure data. -/
theorem linked_wires {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : X × V → Y} {h : V} {L : X →L[ℝ] Y} {D : V →L[ℝ] Y}
    {p : Z → T} {a : Z → ℝ} {b₀ ω : ℝ}
    {c : T} {Λ : T → T →L[ℝ] ℝ} {R : T →L[ℝ] Y}
    {r z : ℝ → ℝ → ℝ} (tor : PeriodicC2Torus r z) (thin : Thin r z)
    (small : ∀ x ∈ K, Metric.infDist x PhaseData.mirrorAxis < 1) (hp : 0 < μ)
    (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = b₀ • unitJet incl (link_ok small) + ∫ z, a z • dipoleJet incl (frame z) ∂ν)
    (pos : ∀ v, 0 ≤ Λ v v)
    (trace : ∀ q : T →L[ℝ] ℝ, q c = 0 → (∀ z, q (p z) = 0) →
      ∃ t : T, 0 ≤ q t ∧ (q t = 0 → q = 0) ∧ q + Λ t = 0)
    (rc : R c = 0) (rp : ∀ z, R (p z) = D (dipoleJet incl (frame z)))
    (irr : Irrational ω) (data : SurfacePairing r z μ L R (D (unitJet incl (link_ok small))) ω)
    {W : Set (X × V)} (nw : W ∈ 𝓝 ((0 : X),h)) :
    ∃ (N : ℕ) (γ : Fin N → ℝ → Space) (b : Fin N → ℝ) (x : X) (z : V),
      (∀ i, LoopOK K (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (x,z) ∈ W ∧ F (x,z) = 0 ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ f, Wires K μ γ b ρ f ∧
        (z : Jet K n) = jet K n (fun y => ∑ i, wireField f μ (b i) (γ i) y) := by
  obtain ⟨N,γ,b,x,z,ok,sep,_,_,eq,nb,zero⟩ :=
    linked_filaments incl cl tor thin small hp frame hf base df fred layer pos trace rc rp irr data nw
  refine ⟨N,γ,b,x,z,ok,sep,nb,zero,?_⟩
  filter_upwards [smooth_wires ok sep μ b] with ρ hρ
  obtain ⟨f,w⟩ := hρ
  exact ⟨f,w,eq.trans (w.jets n).symm⟩

end PlasmaLean.Circular.CoilControl
