/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNormalDensity

/-! # The local plasma term in the normal reaction -/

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


variable {n : ℕ∞ω}

def stretch (_u : WallData v H μ p q b i o U J D W Ψ C) (V : Space → Space) (z : Plane) :=
  let x := movedPoint Ψ o z
  ⟪v.G x,fderiv ℝ V x (v.G x)⟫

def normalLoad (_u : WallData v H μ p q b i o U J D W Ψ C) (V : Space → Space) (γ : ℝ)
    (z : Plane) :=
  let x := movedPoint Ψ o z
  let N := movedNormal Ψ o z
  movedArea Ψ o z * ⟪tractionRate v.G V V (μ*q) γ x N,N⟫

include u

theorem normal_load (V : Space → Space) (γ : ℝ) (z : Plane) :
    let x := movedPoint Ψ o z
    let N := movedNormal Ψ o z
    normalLoad u V γ z =
      staticDensity u z * (fieldDiv V x - ⟪fderiv ℝ V x N,N⟫) -
      movedArea Ψ o z * stretch u V z + strainWeight u γ z * fieldDiv V x := by
  dsimp only [normalLoad,staticDensity,stretch,strainWeight]
  let x := movedPoint Ψ o z
  let N := movedNormal Ψ o z
  change movedArea Ψ o z * ⟪(-(‖v.G x‖^2/2+μ*q)) • (-(fderiv ℝ V x N)) +
    (fieldDiv V x * (-(‖v.G x‖^2/2+μ*q)) - pressureRate v.G V V (μ*q) γ x) • N,N⟫ = _
  dsimp only [N,x]
  rw [pressureRate,sub_self,map_zero,add_zero,inner_add_left,
    real_inner_smul_left,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    u.reg.normal_unit,one_pow]
  ring

theorem normal_regular (a : n ≤ 5) (c : ContDiff ℝ 14 V)
    (h : ContDiff ℝ n (stretch u V)) (γ : ℝ) :
    FaceRegular o n (normalLoad u V γ) := by
  constructor
  · have z : ContDiff ℝ n (movedPoint Ψ o) :=
      (u.reg.point_smooth o).of_le (a.trans (by norm_num))
    have t : ContDiff ℝ n (movedNormal Ψ o) :=
      (u.reg.normal_smooth o).of_le (a.trans (by norm_num))
    have d := (c.fderiv_right (m:=n) (by
      exact (add_le_add_left a 1).trans (by norm_num))).comp z
    have f : ContDiff ℝ n (fun z => fieldDiv V (movedPoint Ψ o z)) := by
      simp_rw [fieldDiv,← trace_eq_div]
      exact (TauCeti.traceCLM ℝ Space).contDiff.comp d
    rw [show normalLoad u V γ = _ from funext (normal_load u V γ)]
    exact (((static_regular u).1.of_le a).mul
      (f.sub ((d.clm_apply t).inner ℝ t))).sub
      (((u.reg.area_smooth o).of_le (a.trans (by norm_num))).mul h) |>.add
      (((weight_five u γ).1.of_le a).mul f)
  intro y z e
  dsimp only [normalLoad,movedPoint]
  rw [e,movedNormal_descends Ψ o _ _ e,movedArea_descends Ψ o _ _ e]

theorem stretch_regular (c : ContDiff ℝ 2 V) : ContDiff ℝ 1 (stretch u V) := by
  have d : ContDiff ℝ 1 (movedPoint Ψ o) := (u.reg.point_smooth o).of_le (by norm_num)
  have t : ContDiff ℝ 1 (v.G ∘ movedPoint Ψ o) := contDiff_iff_contDiffAt.mpr fun z =>
    (field_smooth u z).comp _ d.contDiffAt
  exact t.inner ℝ (((c.fderiv_right (by norm_num)).comp d).clm_apply t)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
