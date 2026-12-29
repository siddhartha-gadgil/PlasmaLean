/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchVacuumDiagonal

/-! # Separation of geometric and physical pressure rates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem continuous_traction {B : Space → Space} (k : ContDiffAt ℝ 1 B x)
    (h : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 V) (p γ : ℝ) :
    ContinuousAt (tractionRate B X V p γ) x := by
  have f (Y : Space → Space) (c : ContDiff ℝ 1 Y) : ContinuousAt (fieldDiv Y) x := by
    unfold fieldDiv
    simp_rw [← trace_eq_div]
    exact ((TauCeti.traceCLM ℝ Space).continuous.comp (c.continuous_fderiv one_ne_zero)).continuousAt
  have d := k.continuousAt_fderiv one_ne_zero
  have a := (h.continuous_fderiv one_ne_zero).continuousAt (x:=x)
  have g := (e.continuous_fderiv one_ne_zero).continuousAt (x:=x)
  have r := k.continuousAt
  have n := r.norm.pow 2
  have i : ContinuousAt (pressureRate B X V p γ) x :=
    (r.inner ((a.clm_apply r).add (d.clm_apply
      (e.continuous.continuousAt.sub h.continuous.continuousAt)))).sub
      ((n.add continuousAt_const).mul (f _ h))
  have v := ((n.div_const (2:ℝ)).add (continuousAt_const (y:=p))).neg
  exact (v.smul g.neg).add ((((f _ e).mul v).sub i).smul continuousAt_const)

theorem zero_pressure (B V : Space → Space) (p γ : ℝ) (x : Space) :
    pressureRate B 0 V p γ x = ⟪B x, fderiv ℝ B x (V x)⟫ := by
  simp [pressureRate,fieldDiv,← trace_eq_div]

include u

theorem traction_int (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 1 V) (e : Continuous Z)
    (r γ : ℝ) :
    Integrable (areaRate Ψ o (fun x => tractionRate v.G X V r γ x (Z x))) cellMeasure := by
  refine sheet_int u ?_ e
  rw [← u.last]
  rintro _ ⟨y,rfl⟩
  exact continuous_traction (field_smooth u y) b c _ _

theorem traction_response (b : ContDiff ℝ 1 X) (c : ContDiff ℝ 1 V) (e : Continuous Z)
    (r γ : ℝ) :
    sheet Ψ o (tractionRate v.G X V r γ) Z - sheet Ψ o (tractionRate v.G 0 V r γ) Z =
      surfaceRate Ψ o v.G X (trace Ψ o Z) r γ := by
  rw [sheet,sheet,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,surfaceRate,
    ← integral_sub (traction_int u b c e r γ) (traction_int u (X:=0) contDiff_const c e r γ)]
  apply integral_congr_ae
  filter_upwards with z
  have a (X : Space → Space) (x : Space) : tractionRate v.G X V r γ x (Z x) =
      (-(‖v.G x‖^2/2+r)) • (-(fderiv ℝ V x (Z x))) +
      (fieldDiv V x * (-(‖v.G x‖^2/2+r)) - pressureRate v.G X V r γ x) • Z x := rfl
  rw [areaRate,areaRate,a,a,trace]
  rw [zero_pressure,pressureRate,pressureRate,Pi.zero_apply,zero_sub,map_sub,map_neg]
  simp only [inner_add_left,real_inner_smul_left,inner_add_right,inner_sub_right,inner_neg_right]
  ring

theorem traction_static (c : ContDiff ℝ 1 V) (r γ : ℝ) :
    sheet Ψ o (tractionRate v.G 0 V r γ) V = movedFlux Ψ o (endFlux V v.G r) := by
  rw [sheet,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with z
  have e : ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [u.last]
    apply u.reg.tangent_perp o (congrFun u.last) z
    rw [v.trace₃]
    exact v.tangent₃ z
  rw [areaRate,areaRate,endFlux_normal (c.differentiable one_ne_zero _)
    ((field_smooth u z).differentiableAt one_ne_zero) (shell_curl u z) e]
  congr 1
  let x := movedPoint Ψ o z
  let n := movedNormal Ψ o z
  change ⟪(-(‖v.G x‖^2/2+r)) • (-(fderiv ℝ V x (V x))) +
    (fieldDiv V x * (-(‖v.G x‖^2/2+r)) - pressureRate v.G 0 V r γ x) • V x,n⟫ = _
  dsimp only [x,n]
  rw [zero_pressure,inner_add_left,real_inner_smul_left,inner_neg_left,real_inner_smul_left,
    WallPath.total,volumeFlux,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm (fderiv ℝ v.G _ (V _))]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
