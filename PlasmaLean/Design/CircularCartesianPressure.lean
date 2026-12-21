/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCartesianBound
public import PlasmaLean.Design.CircularCartesianEstimate
public import PlasmaLean.Design.CircularCartesianSingular

/-! # Pressure correction using the Cartesian volume current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

open scoped ContDiff in
structure BoundedWinding (μ : ℝ) (J : Space → Space) : Prop where
  integrable : Integrable J
  weak : ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → (∫ x, fderiv ℝ φ x (J x)) = 0
  kernel : ∀ x, Integrable (fun y => currentKernel x y (J y))
  bounded : ∃ C D : ℝ, ∀ x, ‖J x‖ ≤ C ∧ ‖volumeField μ J x‖ ≤ D

omit [CompactSpace ↥K] in
theorem bounded_winding {N : ℕ} (m : Fin N → Mount) {ρ : ℝ}
    (clear : ∀ i, (m i).Clear K ρ) (μ : ℝ) (b : Fin N → ℝ) :
    BoundedWinding μ (totalCurrent m ρ b) := by
  have ji := total_integrable m clear b
  obtain ⟨C,cp,cb⟩ := total_bounded m clear b
  have est := field_bound μ ji cp cb (A := 4*π)
    (fun x => ⟨(inverse_square x).1,(inverse_square x).2.le⟩)
  exact ⟨ji,fun _ hf => total_weak m clear b hf,fun x => (est x).1,
    C,‖μ/(4*π)‖ * (C*(4*π) + ∫ y, ‖totalCurrent m ρ b y‖),fun x => ⟨cb x,(est x).2⟩⟩

variable {T X Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The selected centre lines work for every sufficiently small common
cross-section radius. Shape and currents can depend on that radius. -/
theorem cartesian_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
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
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  obtain ⟨N,m,ok,ev⟩ := winding_pressure incl cl tor thin small hp frame hf base df fred
    layer pos trace rc rp irr data nw
  refine ⟨N,m,ok,?_⟩
  filter_upwards [ev] with ρ hρ
  obtain ⟨clear,sep,b,x,z,hx,hz,cut,eq⟩ := hρ
  exact ⟨clear,sep,b,x,z,hx,hz,cut,bounded_winding m clear μ b,
    eq.trans (total_jet m clear μ b n)⟩

end PlasmaLean.Circular.CoilControl
