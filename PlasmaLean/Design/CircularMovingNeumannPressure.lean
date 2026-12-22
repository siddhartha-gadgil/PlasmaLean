/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingLayerPressure
public import PlasmaLean.Design.CircularMovingNewtonRepresentation
public import PlasmaLean.Design.CircularStackPoleVacuum

/-! # Conditional pressure correction from classical exterior Neumann solutions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



open SmoothBoundary

def NeumannSolutions (o : CurvedFace) :=
  ∀ q : Label, ContDiff ℝ 1 q → SmoothBoundary.Periodic q → SmoothBoundary.cell q = 0 →
    ∃ a : HarmonicSide (core o.R o.z)ᶜ, MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      SmoothBoundary.flux o a.Y = q

theorem neumann_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [TopologicalSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z] [IsFiniteMeasure ν]
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    {a : Z → ℝ} {b₀ : ℝ}
    (small : ∀ x ∈ K, Metric.infDist x PhaseData.mirrorAxis < 1) (hp : 0 < μ)
    (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    (cc : Continuous (fun z => (frame z).centre))
    (cu : Continuous (fun z => (frame z).u)) (cv : Continuous (fun z => (frame z).v))
    (ca : Continuous a) {H : Space → Space} (hh : (h : Jet K n) = jet K n H)
    {J : Set Space} (oj : IsOpen J) (sj : K ⊆ J)
    (eq : EqOn H (fun x => b₀ • filamentField μ 1 CoilControl.link 0 (2*Real.pi) x +
      ∫ z, a z • dipole μ (frame z).centre (frame z).u (frame z).v x ∂ν) J)
    (o : CurvedFace) {O : Set Space} {T G : Map3}
    {ξ β : ℝ} (mark : MarkedSeed T G ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (op : IsOpen O) (sub : closure (i.annulus o) ⊆ O)
    (B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ)
    (symm : ∀ x g, B x (L g) = B g (L x))
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) (inj : Function.Injective B)
    (index_zero : Module.finrank ℝ L.ker = Module.finrank ℝ ((Y₁ × Y₂) ⧸ L.range))
    (val₁ : X₁ → Label) (val₂ : X₂ → Label)
    (faithful₁ : ∀ x, val₁ x = 0 → x = 0) (faithful₂ : ∀ x, val₂ x = 0 → x = 0)
    (reg₁ : ∀ x, ContDiff ℝ 2 (val₁ x) ∧
      (∀ s t, val₁ x (s+2*π,t) = val₁ x (s,t)) ∧ ∀ s t, val₁ x (s,t+2*π) = val₁ x (s,t))
    (reg₂ : ∀ x, L x = 0 → ContDiff ℝ 2 (val₂ x.2) ∧
      (∀ s t, val₂ x.2 (s+2*π,t) = val₂ x.2 (s,t)) ∧ ∀ s t, val₂ x.2 (s,t+2*π) = val₂ x.2 (s,t))
    (row : Y₂ → Label) (zero : row 0 = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (lon : ∀ x, i.pressureResponse (val₁ x) (longitudeField + gradient f) = B (x,0) (P 1))
    (middle : ∀ x, ∃ (D : Space → Space) (φ : Space → ℝ),
      VacuumField (i.annulus o) D ∧ ContDiffOn ℝ 2 D O ∧ (∀ q, DifferentiableAt ℝ φ (T q)) ∧
      (∀ q, D (T q) = gradient φ (T q)) ∧ (∀ q, ⟪D (o.toTestFace.map q),o.N q⟫ = 0) ∧
      (∀ q, ⟪D (T q),G q⟫ = row (L (x,0)).2 q) ∧
      ∀ q, fderiv ℝ (i.fluxWeight*val₁ x) q (i.ω,1) =
        i.area q * ⟪D (i.toTestFace.map q),i.N q⟫)
    (c : ∀ z : Frame K, Correction o μ z.centre z.u z.v)
    (test : ∀ z : Frame K, ∀ x, L x = 0 → B x (P 1) = 0 →
      o.pressureResponse (val₂ x.2) (dipole μ z.centre z.u z.v + (c z).b.Y) = B x (D (dipoleJet incl z)))
    (link : ∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x (D (unitJet incl (link_ok small))))
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    (solve : NeumannSolutions o)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cov := closure_minimal cover ck.isClosed
  have cp := ck.of_isClosed_subset isClosed_closure cov
  have ne : (core o.R o.z).Nonempty := by
    obtain ⟨r,pr,go⟩ := oo
    exact ⟨_,(go _ ⟨half_pos pr,half_lt_self pr⟩ 0).1⟩
  have axis : circle 0 ∈ core o.R o.z :=
    mem_pathComponentIn_self (pathComponentIn_nonempty_iff.mp ne)
  let ψ : Frame K → Label := fun z => (c z).potential
  have resp : o.ExteriorResponse (id : Frame K → Frame K) ψ := by
    refine ⟨fun z => (c z).regular,?_⟩
    intro q cq pq mq
    obtain ⟨a,ma,fl⟩ := solve q cq pq mq
    have vac := a.vacuum isClosed_closure.isOpen_compl (compl_subset_compl.mpr subset_closure)
    refine ⟨a.Y,(-μ/4)*Newtonian.mass,
      mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hp.ne') (by norm_num)) Newtonian.mass_pos.ne',a.cy.continuous,vac,?_,?_⟩
    · exact fun y => congrFun fl.symm y
    · intro z
      rw [← fl]
      exact (c z).evaluate oo axis cp a ma (Newtonian.represents o oo axis cp a ma)
        (fun m => z.outside (cov m))
  exact i.layer_pressure incl cl small hp frame hf base df fred cc cu cv ca hh oj sj eq o mark irr
    oi oo nest ran op sub B symm sep inj index_zero val₁ val₂ faithful₁ faithful₂ reg₁ reg₂ row zero
    pos reg lon middle (fun z => ⟨_,(c z).pull,test z⟩) link outPos cover resp nw

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
