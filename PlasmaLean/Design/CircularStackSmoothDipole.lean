/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSmoothPair

/-! # Two pressure jumps via classical dipole identities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



/-- The hypotheses refer to dipole potentials and a single linked response.
No Banach space of boundary potentials, general distributional trace theorem,
or control response operator on arbitrary potentials is required. -/
theorem stack_dipole_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space} {σ ν₀ : ℝ}
    {φ : Z → AnglePoint → ℝ} {a : Z → ℝ} {b₀ ω : ℝ}
    {r z : ℝ → ℝ → ℝ} (tor : PeriodicC2Torus r z) (thin : Thin r z)
    (small : ∀ x ∈ K, Metric.infDist x PhaseData.mirrorAxis < 1) (hp : 0 < μ)
    (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = b₀ • unitJet incl (link_ok small) + ∫ z, a z • dipoleJet incl (frame z) ∂ν)
    (irr : Irrational ω) (green : DipoleGreen φ)
    (data : DipoleStack Ω U S₁ S₂ σ ν₀ r z μ L P
      (D ∘ fun i => dipoleJet incl (frame i)) φ (D (unitJet incl (link_ok small))) ω)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  let p := fun i => dipoleJet incl (frame i)
  have total : ∀ q : traceSpan p →L[ℝ] ℝ, q 0 = 0 → (∀ z, q (traceGen p z) = 0) →
      ∃ t : traceSpan p, 0 ≤ q t ∧ (q t = 0 → q = 0) ∧ q + (0 : traceSpan p →L[ℝ] ℝ) = 0 := by
    intro q q0 ann
    have e := traceGen_total p q ann
    exact ⟨0,le_of_eq q0.symm,fun _ => e,(add_zero q).trans e⟩
  obtain ⟨N,m,ok,ev⟩ := cartesian_pressure (p := traceGen p)
    (Λ := fun _ => 0) incl cl tor thin small hp frame hf base df
    (augment_fredholm fred P) layer (fun _ => le_rfl) total
    (map_zero _) (fun _ => rfl) irr (data.pairing fred green) nw
  refine ⟨N,m,ok,?_⟩
  filter_upwards [ev] with ρ hρ
  obtain ⟨clear,sep,b,⟨⟨x₁,x₂⟩,s⟩,z,hx,hz,cut,bnd,eq⟩ := hρ
  exact ⟨clear,sep,b,x₁,x₂,s,z,hx,hz,cut,bnd,eq⟩

end PlasmaLean.Circular.CoilControl
