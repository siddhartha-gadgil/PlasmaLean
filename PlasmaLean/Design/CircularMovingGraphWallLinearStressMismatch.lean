/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGap

/-! # Pointwise moving pressure and angular work -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {B Z : Space → Space}
    {P R f g : Label} {μ : ℝ}

/-- The last term evaluates the equilibrium pressure difference at the
moving face. The normal and f are both inward, hence their product is
unchanged if both conventions are reversed. -/
def mismatch (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B Z : Space → Space) (μ : ℝ)
    (P R f : Label) (z : Plane) :=
  P z - R z + μ⁻¹ *
    fderiv ℝ (pressureDifference B Z) (movedPoint Ψ i z) (movedNormal Ψ i z) * f z

/-- A continuous jump on the physical surface. -/
def OnFace (i : CurvedFace) (g : Label) := Continuous g ∧ Descends i g

theorem mismatch_face (r : RegularMove Ψ) (j : Continuous
    (normalJump (movedPoint Ψ i) (movedNormal Ψ i) B Z))
    (a : OnFace i P) (b : OnFace i R) (c : OnFace i f) :
    OnFace i (mismatch Ψ i B Z μ P R f) := by
  constructor
  · have k : Continuous (fun z => fderiv ℝ (pressureDifference B Z)
        (movedPoint Ψ i z) (movedNormal Ψ i z)) := by
      have w := j.div (r.area_smooth i).continuous (fun z => (r.area_pos i z).ne')
      refine w.congr fun z => ?_
      rw [Pi.div_apply,normalJump,r.face_area,mul_comm,mul_div_cancel_right₀ _ (r.area_pos i z).ne']
    exact (a.1.sub b.1).add ((continuous_const.mul k).mul c.1)
  intro x y eq
  simp only [mismatch,a.2 x y eq,b.2 x y eq,c.2 x y eq,movedPoint,eq,
    movedNormal_descends Ψ i x y eq]

theorem trace_face {D : Set Space} {Q : ShellL2 D} {d : L2box D ℝ}
    (r : RegularMove Ψ) (s : WallPath.Side D B) (p : range (movedPoint Ψ i) ⊆ closure D)
    (A : Regular Q d) (μ τ : ℝ) : OnFace i (traceP Ψ i B A μ τ) := by
  refine ⟨trace_cont r s p A μ τ,?_⟩
  intro x y e
  simp only [traceP,Function.comp_apply,movedPoint,e]

theorem boundary_sum (r : RegularMove Ψ) (j : Continuous
    (normalJump (movedPoint Ψ i) (movedNormal Ψ i) B Z))
    (a : Continuous P) (b : Continuous R) (c : Continuous f)
    {h : Audit.Surface} (e : (h : Plane → ℝ) =ᵐ[cellMeasure] f) (n : Continuous g) :
    boundary Ψ i (mismatch Ψ i B Z μ P R f) g =
      boundary Ψ i P g - boundary Ψ i R g +
      μ⁻¹ * sheet (normalJump (movedPoint Ψ i) (movedNormal Ψ i) B Z) h g := by
  let j₁ := normalJump (movedPoint Ψ i) (movedNormal Ψ i) B Z
  have q : sheet j₁ h g = ∫ z, f z * (j₁ z * g z) ∂cellMeasure := by
    apply integral_congr_ae
    filter_upwards [e] with z hz
    rw [hz]
  have j₂ := (r.area_smooth i).continuous
  have p := cell_integrable (j₂.mul (a.mul n))
  have o := cell_integrable (j₂.mul (b.mul n))
  have t := (cell_integrable (c.mul (j.mul n))).const_mul μ⁻¹
  unfold boundary
  unfold j₁ at q
  erw [q,← integral_const_mul,← integral_sub p o]
  erw [← integral_add (p.sub o) t]
  apply integral_congr_ae
  filter_upwards with z
  simp only [mismatch,normalJump,r.face_area,Pi.mul_apply,Pi.sub_apply]
  ring

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
