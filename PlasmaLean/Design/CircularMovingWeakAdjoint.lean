/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakPair

/-! # The pressure adjoint by a weak dipole correction -/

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


def WeakCorrection (o : CurvedFace) (μ : ℝ) (y u v : Space)
    (b : ShellL2 (core o.R o.z)ᶜ) : Prop :=
  b ∈ gradientSpace (core o.R o.z)ᶜ ∧
    ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    (∫ x in (core o.R o.z)ᶜ, ⟪b x,gradient φ x⟫) =
      -SmoothBoundary.cell (SmoothBoundary.flux o (dipole μ y u v) * (φ ∘ o.toTestFace.map))

theorem weak_adjoint (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core o.R o.z) (cp : IsCompact (closure (core o.R o.z)))
    {g : Label} (cg : ContDiff ℝ 2 g) (pg : SmoothBoundary.Periodic g)
    (a : HarmonicSide (core o.R o.z)ᶜ) (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (tr : ShapeTrace o o.Y g a.Y) {y u v : Space} (hy : y ∉ closure (core o.R o.z))
    {b : ShellL2 (core o.R o.z)ᶜ} (weak : o.WeakCorrection μ y u v b) :
    o.pressureResponse g (dipole μ y u v) - ⟪b,ma.toLp a.Y⟫ =
      μ/4 * Newtonian.mass * ⟪a.Y y,cross u v⟫ := by
  obtain ⟨z,mz,ez,pair⟩ := o.weak_pair oo axis cp a ma μ hy u v
  have bz : b = z := (o.dipole_neumann oo axis cp μ hy u v).unique weak ⟨mz,ez⟩
  have off : y ∉ range o.toTestFace.map := by
    rw [o.closure_core_eq oo] at hy
    exact fun h => hy (Or.inr h)
  let p := dipolePotential μ y u v ∘ o.toTestFace.map
  have c : ContDiff ℝ 1 p := contDiff_iff_contDiffAt.mpr fun q =>
    (dipole_regular μ y u v (fun e => off ⟨q,e⟩)).comp q (o.ak q trivial).contDiffAt
  have per : SmoothBoundary.Periodic p :=
    ⟨fun x t => congrArg (dipolePotential μ y u v) (by simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_θ (x,t)),
     fun x t => congrArg (dipolePotential μ y u v) (by simpa [TestFace.map] using o.emb.periodicTorus.torusMap_add_φ (x,t))⟩
  have pull (q) : torusForm (dipole μ y u v) o.R o.z q = fderiv ℝ p q := by
    have ne : o.toTestFace.map q ≠ y := fun e => off ⟨q,e⟩
    unfold p
    rw [fderiv_comp q ((dipole_regular μ y u v ne).differentiableAt one_ne_zero)
      (show DifferentiableAt ℝ o.toTestFace.map q from (o.ak q trivial).differentiableAt)]
    exact ContinuousLinearMap.ext fun w => (dipole_gradient μ y u v ne _).symm
  obtain ⟨cw,wa,wu⟩ := o.weighted cg pg.first pg.second
  have r : SmoothBoundary.cell ((o.fluxWeight*g) * SmoothBoundary.along o.ω p) =
      o.pressureResponse g (dipole μ y u v) := o.response_test g p _ pull
  have ev := (Newtonian.represents o oo axis cp a ma).bare hy off μ u v
  rw [← r,SmoothBoundary.parts (cw.of_le (by norm_num)) ⟨wa,wu⟩ c per o.ω,
    ← tr.outer_flux,bz,pair]
  unfold p
  linear_combination -ev

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
