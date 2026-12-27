/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphJointControl
public import PlasmaLean.Design.CircularMovingGraphLoopVacuum
public import PlasmaLean.Design.CircularMovingIncidentRealized

/-! # Physical incident directions from normalized loop traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open TraceProduct

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}

/-- Recover physical field changes by evaluating the prescribed incident jets
on the outer boundary and rescaling their harmonic corrections. -/
theorem loop_directions (i o : CurvedFace) (h : loopSpan K n μ) {l : ℝ} (pl : 0 < l)
    (A B C D : (SurfacePair × ℝ) × loopSpan K n μ → VectorModes)
    (inc : range o.toTestFace.map ⊆ K)
    (ok : LoopOK K link)
    (a : loopSpan K n μ → HarmonicSide (core o.R o.z)ᶜ)
    (ma : ∀ z, MemLp (a z).Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (pairs : ∀ w, i.FieldChange (spectralTrace (s := 18) (by norm_num)) A B
        (incidentPath SurfacePair h w) 0 ∧
        o.FieldChange (spectralTrace (s := 18) (by norm_num)) C D
          (incidentPath SurfacePair h w) (l⁻¹ • loop_field w + (a w).Y)) :
    let t := spectralTrace (s := 18) (by norm_num)
    let change := fun (w : loopSpan K n μ) (Y : Space → Space) =>
      i.FieldChange t A B (incidentPath SurfacePair h w) 0 ∧
      o.FieldChange t C D (incidentPath SurfacePair h w) (l⁻¹ • Y)
    (∀ z : Frame K, ∃ g : HarmonicSide (core o.R o.z)ᶜ,
      MemLp g.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      change (dipoleJet (K := K) (n := n) (μ := μ) le_rfl z) (dipole μ z.centre z.u z.v + g.Y)) ∧
    (∃ φ : Space → ℝ, (∀ r, ContDiffAt ℝ 1 φ (o.toTestFace.map r)) ∧
      change (unitJet (K := K) (n := n) (μ := μ) le_rfl ok) (linkField μ 1 + gradient φ)) := by
  intro t change
  have ch (z : loopSpan K n μ) (Y : Space → Space)
      (e : ∀ q, Y (o.toTestFace.map q) = loop_field z (o.toTestFace.map q) +
        l • (a z).Y (o.toTestFace.map q)) : change z Y := by
    refine ⟨(pairs z).1,(pairs z).2.1,fun q => ?_⟩
    have v := (pairs z).2.2 q
    rw [Pi.smul_apply,e,smul_add,inv_smul_smul₀ pl.ne']
    exact v
  constructor
  · intro z
    let w : loopSpan K n μ := dipoleJet (K := K) (n := n) (μ := μ) le_rfl z
    refine ⟨scale_harmonic (a w) l,(ma w).const_smul l,ch w _ ?_⟩
    · intro q
      let x : ↥K := ⟨o.toTestFace.map q,inc (mem_range_self q)⟩
      have off : K ⊆ ({z.centre}ᶜ : Set Space) := by
        rintro _ hx (rfl : _ = z.centre)
        exact z.outside hx
      have e : loop_field w x = dipole μ z.centre z.u z.v x :=
        (loop_field_eval w x).trans (jetValue_vacuum (dipole_vacuum μ z.centre z.u z.v) off n x)
      exact congrArg (· + l • (a w).Y x) e.symm
  · let w : loopSpan K n μ := unitJet (K := K) (n := n) (μ := μ) le_rfl ok
    let g := scale_harmonic (a w) l
    refine ⟨g.u,fun _ => g.cu.contDiffAt,ch w _ ?_⟩
    intro q
    let x : ↥K := ⟨o.toTestFace.map q,inc (mem_range_self q)⟩
    have off : K ⊆ (range link)ᶜ := by
      rintro _ hx ⟨s,rfl⟩
      exact ok.2.2.2.1 s hx
    have e : loop_field w x = linkField μ 1 x :=
      (loop_field_eval w x).trans (jetValue_vacuum (link_vacuum μ 1) off n x)
    have m : (x : Space) ∈ (core o.R o.z)ᶜ := fun hx =>
      pathComponentIn_subset hx (mem_range_self q)
    have v : gradient g.u x = g.Y x := by
      apply ext_inner_right ℝ
      intro y
      rw [inner_gradient_left,g.grad x m]
    exact congrArg₂ (· + ·) e.symm v

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
