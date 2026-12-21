/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilShrink
public import PlasmaLean.Design.CircularCoilPhysicalSubspace
public import PlasmaLean.Design.CircularCoilPassage
public import PlasmaLean.Design.CircularCoilVacuum

/-! # Moving-boundary correction with actual Biot–Savart filament jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

/-- A plane frame fixes both the oriented normal and the normalization of the dipole. -/
structure Frame (K : Set Space) where
  centre : Space
  u : Space
  v : Space
  outside : centre ∉ K
  independent : LinearIndependent ℝ ![u,v]

theorem dipole_mem (incl : loopSpan K n μ ≤ V) (f : Frame K) :
    jet K n (dipole μ f.centre f.u f.v) ∈ V := by
  apply incl
  apply mem_closure_of_tendsto (ring_limit μ n f.outside f.independent)
  filter_upwards [small_rings f.outside f.independent] with r ok
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,ok,rfl⟩)

def dipoleJet (incl : loopSpan K n μ ≤ V) (f : Frame K) : V :=
  ⟨_,dipole_mem incl f⟩

def unitJet (incl : loopSpan K n μ ≤ V) {c : ℝ → Space} (ok : LoopOK K c) : V :=
  ⟨_,loop_mem incl c ok⟩

theorem unit_incident (incl : loopSpan K n μ ≤ V) {c : ℝ → Space} (ok : LoopOK K c) :
    unitJet incl ok ∈ incident (restrictedLoops incl) := by
  obtain ⟨w,hw,e⟩ := restricted_incident incl c ok
  rwa [← show w = unitJet incl ok from Subtype.ext e]

variable {T X Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The incident space can be any closed subspace containing the allowed
loop jets. The analytic boundary and layer hypotheses are explicit. -/
theorem sheet_to_filaments {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : X × V → Y} {h : V} {L : X →L[ℝ] Y} {D : V →L[ℝ] Y}
    {p : Z → T} {a : Z → ℝ} {b₀ ω : ℝ}
    {c : T} {Λ : T → T →L[ℝ] ℝ} {R : T →L[ℝ] Y}
    {m : ℝ → Space} (mer : LoopOK K m) (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F (L.coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = b₀ • unitJet incl mer + ∫ z, a z • dipoleJet incl (frame z) ∂ν)
    (pos : ∀ v, 0 ≤ Λ v v)
    (trace : ∀ q : T →L[ℝ] ℝ, q c = 0 → (∀ z, q (p z) = 0) →
      ∃ t : T, 0 ≤ q t ∧ (q t = 0 → q = 0) ∧ q + Λ t = 0)
    (rc : R c = 0) (rp : ∀ z, R (p z) = D (dipoleJet incl (frame z)))
    (irr : Irrational ω) (data : PressurePairing L R (D (unitJet incl mer)) ω)
    {W : Set (X × V)} (nw : W ∈ 𝓝 ((0 : X),h)) :
    ∃ (N : ℕ) (γ : Fin N → ℝ → Space) (b : Fin N → ℝ) (x : X) (z : V),
      (∀ i, LoopOK K (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      let B := fun y => ∑ i, filamentField μ (b i) (γ i) 0 (2*π) y
      K ⊆ (⋃ i, range (γ i))ᶜ ∧ Vacuum.VacuumField (⋃ i, range (γ i))ᶜ B ∧
      (z : Jet K n) = jet K n B ∧ (x,z) ∈ W ∧ F (x,z) = 0 := by
  let : CompleteSpace V := cl.completeSpace_coe
  have mem := unit_incident incl mer
  have sol := sheet_to_sources hf base df fred layer
    (Submodule.smul_mem _ b₀ (Submodule.subset_span mem))
    (fun z => dipole_in_span incl (frame z).outside (frame z).independent rfl)
    pos trace rc rp irr data mem nw
  obtain ⟨N,γ,b,x,z,ok,disj,jetEq,mw,zero⟩ := restricted_physical_solution incl sol
  obtain ⟨sep,vac⟩ := filament_vacuum μ b ok
  exact ⟨N,γ,b,x,z,ok,disj,sep,vac,jetEq,mw,zero⟩

end PlasmaLean.Circular.CoilControl
