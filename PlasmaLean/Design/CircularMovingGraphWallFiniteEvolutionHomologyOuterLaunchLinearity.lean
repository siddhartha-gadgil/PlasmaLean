/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetry

/-! # Linearity of the vacuum and sheet response -/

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


set_option maxHeartbeats 600000 in
theorem material_int {B : Space → Space} (s : Side D B)
    (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z) (r : ℝ) :
    IntegrableOn (fun x => Material.contract (stressRate (B x) r (fderiv ℝ V x))
      (fderiv ℝ Z x)) D := by
  simp only [tangent_law,← trace_eq_div]
  have a := (c.continuous_fderiv one_ne_zero).continuousOn (s:=closure D)
  have b := (e.continuous_fderiv one_ne_zero).continuousOn (s:=closure D)
  have t := (TauCeti.traceCLM ℝ Space).continuous
  have f := t.comp_continuousOn a
  have g := t.comp_continuousOn b
  have k := t.comp_continuousOn (b.clm_comp a)
  have d := a.clm_apply s.cont
  have m := b.clm_apply s.cont
  have n := s.cont.norm.pow 2
  exact side_int s (((d.sub (f.smul s.cont)).inner m).add
    (((((f.mul n).div_const 2).sub (s.cont.inner d)).add
      ((continuousOn_const.mul f).div_const 3)).mul g) |>.add
    (((n.div_const 2).add continuousOn_const).mul k))

theorem material_add {B : Space → Space} (s : Side D B)
    (c : ContDiff ℝ 1 V) (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z) (r : ℝ) :
    materialPair D B V (X+Z) r = materialPair D B V X r + materialPair D B V Z r := by
  rw [materialPair,materialPair,materialPair,← integral_add (material_int s c a r) (material_int s c e r)]
  apply setIntegral_congr_fun s.md
  intro x _
  dsimp only [Material.contract]
  rw [fderiv_add (a.differentiable one_ne_zero x) (e.differentiable one_ne_zero x),
    ContinuousLinearMap.comp_add,map_add]

theorem variation_add (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z) (x : Space) :
    firstVariation (X+Z) x = firstVariation X x + firstVariation Z x := by
  simp only [firstVariation,fieldDiv,← trace_eq_div,
    fderiv_add (a.differentiable one_ne_zero x) (e.differentiable one_ne_zero x),
    map_add]
  have f (r s : ℝ) : (r+s) • ContinuousLinearMap.id ℝ Space =
      r • ContinuousLinearMap.id ℝ Space + s • ContinuousLinearMap.id ℝ Space := by
    ext1 x
    exact _root_.add_smul r s x
  rw [f]
  abel

theorem hidden_add {B : Space → Space} (s : Side D B)
    (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z) :
    hidden s (show ContDiff ℝ 1 (X+Z) from a.add e) = hidden s a + hidden s e := by
  rw [← variation_project,← variation_project,← variation_project,← map_add]
  congr 1
  apply Lp.ext
  filter_upwards [(variation_mem s (show ContDiff ℝ 1 (X+Z) from a.add e)).coeFn_toLp,
    Lp.coeFn_add ((variation_mem s a).toLp _) ((variation_mem s e).toLp _),
    (variation_mem s a).coeFn_toLp,(variation_mem s e).coeFn_toLp] with x p u v w
  rw [p,u,Pi.add_apply,v,w]
  rw [variation_add a e]
  change -(firstVariation X x (B x) + firstVariation Z x (B x)) = _
  abel

theorem vacuum_add {B : Space → Space} (s : Side D B)
    (c : ContDiff ℝ 1 V) (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z) :
    vacuumRate s c (show ContDiff ℝ 1 (X+Z) from a.add e) = vacuumRate s c a + vacuumRate s c e := by
  rw [vacuumRate,vacuumRate,vacuumRate,material_add s c a e,hidden_add s a e,inner_add_left]
  ring

theorem trace_add (Ψ : Space ≃ₜ Space) (o : CurvedFace) (X Z : Space → Space) :
    trace Ψ o (X+Z) = trace Ψ o X + trace Ψ o Z := by
  funext y
  rw [trace,Pi.add_apply,inner_add_left]
  rfl

include u

theorem traction_add (c : ContDiff ℝ 1 V) (b : ContDiff ℝ 1 Y)
    (a : Continuous X) (e : Continuous Z) (r γ : ℝ) :
    sheet Ψ o (tractionRate v.G Y V r γ) (X+Z) =
      sheet Ψ o (tractionRate v.G Y V r γ) X + sheet Ψ o (tractionRate v.G Y V r γ) Z := by
  rw [sheet,sheet,sheet,Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,
    Outer.Affine.flux_rate u.reg,← integral_add (traction_int u b c a r γ) (traction_int u b c e r γ)]
  apply integral_congr_ae
  filter_upwards with z
  rw [areaRate,areaRate,areaRate,Pi.add_apply,map_add,inner_add_left,mul_add]

theorem reduced_add (c : ContDiff ℝ 1 V) (a : ContDiff ℝ 1 X) (e : ContDiff ℝ 1 Z) :
    reduced u c (show ContDiff ℝ 1 (X+Z) from a.add e) = reduced u c a + reduced u c e := by
  rw [reduced,reduced,reduced,vacuum_add _ c a e,
    traction_add u (Y:=0) c contDiff_const a.continuous e.continuous]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
