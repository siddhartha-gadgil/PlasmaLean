/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBundleCurrent
public import PlasmaLean.Design.CircularBundleIntegral
public import PlasmaLean.Design.CircularBundleSolution
public import PlasmaLean.Design.CircularWireSelection

/-! # Inverse-radius volume currents for the pressure equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

open scoped ContDiff in
theorem winding_jets {N : ℕ} {m : Fin N → Mount} {ρ : ℝ}
    (clear : ∀ i, (m i).Clear K ρ) (μ : ℝ) (b : Fin N → ℝ) (n : ℕ) :
    jet K n (fun x => ∑ i, (m i).winding μ ρ (b i) x) =
      ∑ i, b i • (m i).meanJet K n μ ρ := by
  have sm (i) (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ ((m i).winding μ ρ (b i)) x := by
    rw [Mount.winding_field]
    exact (contDiffAt_const (c := b i)).smul
      (disk_smooth (clear i).2.1 ((m i).smooth μ (clear i)) x hx)
  rw [jet_sum n _ sm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Mount.winding_field, jet_smul n (disk_smooth (clear i).2.1 ((m i).smooth μ (clear i))),
    disk_jet (clear i).2.1 n ((m i).smooth μ (clear i))]
  rfl

variable {T X Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The selected centre lines work for every sufficiently small common
cross-section radius. Shape and currents can depend on that radius. -/
theorem winding_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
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
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x : X) (z : V), (x,z) ∈ W ∧ F (x,z) = 0 ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          (z : Jet K n) = jet K n (fun y => ∑ i, (m i).winding μ ρ (b i) y) := by
  let : CompleteSpace V := cl.completeSpace_coe
  have mem := circle_incident incl (link_ok small) link_round
  have sol := sheet_to_sources hf base df fred layer
    (Submodule.smul_mem _ b₀ (Submodule.subset_span mem))
    (fun z => circle_span incl (frame z)) pos trace rc rp irr
    (normalize_link tor thin hp data) mem nw
  obtain ⟨N,m,ok,evt⟩ := bundle_solution incl cl sol
  refine ⟨N,m,ok,?_⟩
  filter_upwards [evt] with ρ hρ
  obtain ⟨clear,sep,b,x,z,hx,hz,eq⟩ := hρ
  exact ⟨clear,sep,b,x,z,hx,hz,fun i =>
    (m i).winding_cut (b i) (clear i).1 (clear i).2.1,
    eq.trans (winding_jets clear μ b n).symm⟩

end PlasmaLean.Circular.CoilControl
