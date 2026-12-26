/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShellTest
public import PlasmaLean.Design.CircularMovingShapeZero

/-! # Recovering the intermediate response from the two shape rows -/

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

theorem row_pressure
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    (hp : 0 < μ)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    {H : Space → Space} (hh : (h : Jet K n) = jet K n H)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z)
    (o : CurvedFace) {O : Set Space} {T : Map3}
    {ξ β : ℝ} (mark : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (op : IsOpen O) (sub : closure (i.annulus o) ⊆ O)
    (B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ)
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) (inj : Function.Injective B)
    (index_zero : Module.finrank ℝ L.ker = Module.finrank ℝ ((Y₁ × Y₂) ⧸ L.range))
    (val₁ : X₁ → Label) (val₂ : X₂ → Label)
    (faithful₁ : ∀ x, val₁ x = 0 → x = 0) (faithful₂ : ∀ x, val₂ x = 0 → x = 0)
    (reg₁ : ∀ x, ContDiff ℝ 2 (val₁ x) ∧
      (∀ s t, val₁ x (s+2*π,t) = val₁ x (s,t)) ∧ ∀ s t, val₁ x (s,t+2*π) = val₁ x (s,t))
    (reg₂ : ∀ x, ContDiff ℝ 2 (val₂ x) ∧
      (∀ s t, val₂ x (s+2*π,t) = val₂ x (s,t)) ∧ ∀ s t, val₂ x (s,t+2*π) = val₂ x (s,t))
    (atZero : val₂ 0 = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (lon : ∀ x, i.pressureResponse (val₁ x) (longitudeField + gradient f) = B (x,0) (P 1))
    (firstRow : Y₁ × Y₂ → Label) (secondRow : Y₂ → Label) (scale : ℝ)
    (area : ∀ x y, B x y = scale * (weightedRow i (val₁ x.1) (firstRow y) +
      weightedRow o (val₂ x.2) (secondRow y.2)))
    (shape : ∀ x : X₁ × X₂, ShapeDerivative i o (val₁ x.1) (val₂ x.2))
    (zero : secondRow 0 = 0)
    (shellReg : ∀ x, ContDiffOn ℝ 2 (shape (x,0)).shell.Y O)
    (rows : ∀ x, firstRow (L x) =
        shapeRow i (val₁ x.1) (shape x).innerSide.Y (shape x).shell.Y ∧
      secondRow (L x).2 = shapeRow o (val₂ x.2) (shape x).shell.Y (shape x).outside.Y)
    (test : ∀ (z : Frame K) x, L x = 0 →
      μ/4 * Newtonian.mass * ⟪(shape x).outside.Y z.centre,cross z.u z.v⟫ =
        B x (D (dipoleJet incl z)))
    (link : ∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x (D (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))))
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  have co := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ↥K))
  have cp' := co.of_isClosed_subset isClosed_closure (closure_minimal cover co.isClosed)
  have ax : circle 0 ∈ core o.R o.z := by
    obtain ⟨d,pd,go⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pd,half_lt_self pd⟩ 0).1⟩)
  have lab (q : Plane) : ∃ z, o.toTestFace.map z = T q :=
    show T q ∈ range o.toTestFace.map by rw [ran]; exact mem_range_self q
  choose Z hz using lab
  let row := fun (y : Y₂) (q : Plane) => -secondRow y (Z q)
  refine i.shape_pressure incl cl hp hf base df fred hh s out cp radius thin sc vac inc
    o mark irr oi oo nest ran op sub B sep inj index_zero val₁ val₂ faithful₁ faithful₂
    reg₁ reg₂ row (by funext q; simp [row,zero]) pos reg lon ?_ firstRow secondRow scale area
    shape rows test link outPos cover nw
  intro x
  have null {k : Label} {B Y : Space → Space} (e : k = 0) (t : ShapeTrace o B k Y) :
      SmoothBoundary.flux o Y = 0 := by
    subst k
    exact t.zero_flux
  have t := null atZero (shape (x,0)).second
  have u := null atZero (shape (x,0)).outerTrace
  have gone := (shape (x,0)).outside.zero_neumann oo ax cp' u
  obtain ⟨v,d,p,fix,r,fl⟩ := i.shell_test o oo nest (shape (x,0)) atZero t
    gone hz (rows (x,0)).2
  exact ⟨_,_,v,shellReg x,d,p,fix,r,fl⟩

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
