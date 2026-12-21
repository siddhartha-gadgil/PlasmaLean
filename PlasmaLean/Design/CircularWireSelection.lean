/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireCircles
public import PlasmaLean.Design.CircularWireFrame

/-! # Exact correction with circles for arbitrary dipole frames -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

theorem circle_span (incl : loopSpan K n μ ≤ V) (m : Frame K) :
    dipoleJet incl m ∈ closure (Submodule.span ℝ (incident (circles incl)) : Set V) := by
  obtain ⟨u,v,a,hu,hv,ho,ind,e⟩ := round_dipole m μ n
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,mem_preimage]
  change jet K n (dipole μ m.centre m.u m.v) ∈ _
  rw [e]
  apply mem_closure_of_tendsto ((ring_limit μ n m.outside ind).const_smul a)
  filter_upwards [self_mem_nhdsWithin,small_rings m.outside ind] with r hr ok
  have rd : Round (ringPath m.centre u v r) := ⟨_,_,_,_,hr,hu,hv,ho,rfl⟩
  have h := Submodule.subset_span (R := ℝ) (circle_incident incl ok rd)
  exact ⟨a • (r⁻¹*r⁻¹) • unitJet incl ok, Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h),rfl⟩

variable {T X Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- No orthogonality assumption on the input dipole frames is needed. -/
theorem linked_circles {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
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
      (∀ i, LoopOK K (γ i)) ∧ (∀ i, Round (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (z : Jet K n) = jet K n (fun y => ∑ i, filamentField μ (b i) (γ i) 0 (2*π) y) ∧
      (x,z) ∈ W ∧ F (x,z) = 0 := by
  let : CompleteSpace V := cl.completeSpace_coe
  have mem := circle_incident incl (link_ok small) link_round
  have sol := sheet_to_sources hf base df fred layer
    (Submodule.smul_mem _ b₀ (Submodule.subset_span mem))
    (fun z => circle_span incl (frame z)) pos trace rc rp irr
    (normalize_link tor thin hp data) mem nw
  exact circle_solution incl sol

end PlasmaLean.Circular.CoilControl
