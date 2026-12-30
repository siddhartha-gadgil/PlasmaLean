/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMagnetic
public import PlasmaLean.Design.CircularMovingGraphAuditOriented

/-! # Tangential cancellation of the difference of two pullbacks -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- The difference is closed in each cell and has zero tangential
trace on every pointwise fixed face. -/
def discrepancy (Φ χ : Space ≃ₜ Space) (Y : Space → Space) : Space → Space :=
  covector Φ Y - covector χ Y

private theorem lagrange (a b u v : Space) :
    ⟪cross a b,cross u v⟫ = ⟪a,u⟫ * ⟪b,v⟫ - ⟪a,v⟫ * ⟪b,u⟫ := by
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem discrepancy_tangent {L : Map3} (w : ContDiff ℝ 2 Φ) (z : ContDiff ℝ 2 χ)
    (a : Differentiable ℝ L) (e : EqOn Φ χ (range L)) (q t : Plane) :
    ⟪discrepancy Φ χ Y (L q),fderiv ℝ L q t⟫ = 0 := by
  have same : Φ ∘ L = χ ∘ L := funext fun x => e (mem_range_self x)
  have d := congrArg (fun h : Map3 => fderiv ℝ h q t) same
  rw [fderiv_comp _ (w.differentiable (by norm_num) _) (a _),
    fderiv_comp _ (z.differentiable (by norm_num) _) (a _),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at d
  rw [discrepancy,Pi.sub_apply,inner_sub_left,covector,covector,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    d,e (mem_range_self q),sub_self]

def curlProbe (P : Space → Space) (ψ : Space → ℝ) (e : Space) (x : Space) :=
  ψ x • cross e (P x)

theorem probe_smooth (c : ContDiff ℝ 1 P) {ψ : Space → ℝ} (a : ContDiff ℝ 1 ψ)
    (e : Space) : ContDiff ℝ 1 (curlProbe P ψ e) :=
  a.smul ((crossBilinear e).contDiff.comp c)

theorem zero_probe {L : Map3} (reg : RegularMove Ψ) (m : movedPoint Ψ i = L)
    (w : ContDiff ℝ 2 Φ) (z : ContDiff ℝ 2 χ)
    (e : EqOn Φ χ (range L)) (ψ : Space → ℝ) (d : Space) :
    movedFlux Ψ i (curlProbe (discrepancy Φ χ Y) ψ d) = 0 := by
  obtain ⟨σ,s⟩ := i.flux_orientation
  have orient := Meridian.oriented reg m (σ := σ) s
  have a : Differentiable ℝ L := by
    rw [← m]
    exact (reg.smooth.differentiable (by norm_num)).comp fun q =>
      (i.ak q trivial).differentiableAt
  apply integral_eq_zero_of_ae
  filter_upwards with t
  have r := discrepancy_tangent (Y := Y) w z a e t
  have b := lagrange d (discrepancy Φ χ Y (L t)) (fderiv ℝ L t (1,0)) (fderiv ℝ L t (0,1))
  rw [orient.2,real_inner_smul_right,r,r,mul_zero,mul_zero,sub_zero] at b
  have nz : σ ≠ 0 := fun h => by simpa [h] using orient.1
  have h := (mul_eq_zero.mp b).resolve_left (mul_ne_zero nz (reg.area_pos i t).ne')
  rw [reg.flux_eq i,m,curlProbe,real_inner_smul_left,h,mul_zero,mul_zero]
  rfl

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
