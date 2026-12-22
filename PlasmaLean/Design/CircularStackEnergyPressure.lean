/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackEnergyTrace
public import PlasmaLean.Design.CircularMovingFaceStack

/-! # Finite coils from classical harmonic matching -/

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



open Construction.Flow.Persist Construction.Flow.PhaseData

/-- Finite winding correction on a physical outer face using matched harmonic
solutions for the remaining scalar trace condition. -/
theorem stack_energy_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space} {σ ν₀ : ℝ}
    {φ : Z → AnglePoint → ℝ} {a : Z → ℝ} {b₀ : ℝ}
    (i : CurvedFace) (out : i.Outward (core i.R i.z)) (pos : ∀ a u, 0 < i.R a u)
    (sub : core i.R i.z ⊆ K)
    (small : ∀ x ∈ K, Metric.infDist x PhaseData.mirrorAxis < 1) (hp : 0 < μ)
    (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = b₀ • unitJet incl (link_ok small) + ∫ z, a z • dipoleJet incl (frame z) ∂ν)
    (green : SmoothBoundary.ClassicalTrace i φ)
    (data : DipoleStack Ω U S₁ S₂ σ ν₀ i.R i.z μ L P
      (D ∘ fun i => dipoleJet incl (frame i)) φ (D (unitJet incl (link_ok small))) i.ω)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cov := closure_minimal sub ck.isClosed
  have cp := ck.of_isClosed_subset isClosed_closure cov
  have inc : range i.toTestFace.map ⊆ K := by
    rw [i.closure_core_eq out] at cov
    exact subset_union_right.trans cov
  exact stack_dipole_pressure incl cl i.periodic_c2 (i.thin_of_cover pos inc small)
    small hp frame hf base df fred layer i.irr (green.certificate out op cp) data nw

end PlasmaLean.Circular.CoilControl
