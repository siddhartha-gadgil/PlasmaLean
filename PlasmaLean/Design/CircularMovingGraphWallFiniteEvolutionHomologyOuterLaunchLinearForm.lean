/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPolarized
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSpinStrain

/-! # Real bilinearity of the polarized response -/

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


theorem variation_smul (e : ContDiff ℝ 1 Z) (r : ℝ) (x : Space) :
    firstVariation (r • Z) x = r • firstVariation Z x := by
  simp only [firstVariation,fieldDiv,← trace_eq_div,
    fderiv_const_smul (e.differentiable one_ne_zero x),map_smul,smul_eq_mul,smul_sub]
  have f (r s : ℝ) : (r*s) • ContinuousLinearMap.id ℝ Space =
      r • (s • ContinuousLinearMap.id ℝ Space) := by
    ext1 x
    exact mul_smul r s x
  rw [f]

theorem hidden_smul {B : Space → Space} (s : Side D B)
    (e : ContDiff ℝ 1 Z) (r : ℝ) :
    hidden s (show ContDiff ℝ 1 (r • Z) from e.const_smul r) = r • hidden s e := by
  rw [← variation_project,← variation_project,← map_smul]
  congr 1
  apply Lp.ext
  filter_upwards [(variation_mem s (show ContDiff ℝ 1 (r • Z) from e.const_smul r)).coeFn_toLp,
    Lp.coeFn_smul r ((variation_mem s e).toLp _),(variation_mem s e).coeFn_toLp] with x a b d
  rw [a,b,Pi.smul_apply,d,variation_smul e]
  exact (smul_neg r (firstVariation Z x (B x))).symm

theorem vacuum_smul {B : Space → Space} (s : Side D B)
    (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z) (r : ℝ) :
    vacuumRate s c (show ContDiff ℝ 1 (r • Z) from e.const_smul r) =
      r * vacuumRate s c e := by
  rw [vacuumRate,vacuumRate,hidden_smul s e r,real_inner_smul_left,mul_sub,
    materialPair,materialPair,← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun s.md
  intro x _
  dsimp only [Material.contract]
  rw [fderiv_const_smul (e.differentiable one_ne_zero x),ContinuousLinearMap.comp_smul,
    map_smul,smul_eq_mul]

theorem trace_smul (Ψ : Space ≃ₜ Space) (o : CurvedFace) (r : ℝ) (Z : Space → Space) :
    trace Ψ o (r • Z) = r • trace Ψ o Z := by
  funext y
  rw [trace,Pi.smul_apply,real_inner_smul_left]
  rfl

include u

theorem reduced_smul (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z) (r : ℝ) :
    reduced u c (show ContDiff ℝ 1 (r • Z) from e.const_smul r) =
      r * reduced u c e := by
  rw [reduced,reduced,vacuum_smul _ c e r,mul_sub,sheet,sheet,
    Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [areaRate,areaRate,Pi.smul_apply,map_smul,real_inner_smul_left,mul_left_comm]

theorem form_add (c : ContDiff ℝ 2 V) (a : ContDiff ℝ 2 X) (e : ContDiff ℝ 2 Z) :
    form u (trace Ψ o V) (trace Ψ o X + trace Ψ o Z) =
      form u (trace Ψ o V) (trace Ψ o X) + form u (trace Ψ o V) (trace Ψ o Z) := by
  obtain ⟨_,d,_,s,t⟩ := wall_lift u c
  obtain ⟨Y,f,_,r,b⟩ := wall_lift u a
  obtain ⟨A,l,_,w,j⟩ := wall_lift u e
  have k : tsupport (Y+A) ⊆ W := (tsupport_add Y A).trans (union_subset r w)
  rw [← t,← b,← j,← trace_add,
    ← form_compact u d (show ContDiff ℝ 2 (Y+A) from f.add l) s k,
    ← form_compact u d f s r,← form_compact u d l s w]
  exact reduced_add u _ _ _

theorem form_smul (c : ContDiff ℝ 2 V) (e : ContDiff ℝ 2 Z) (r : ℝ) :
    form u (trace Ψ o V) (r • trace Ψ o Z) =
      r * form u (trace Ψ o V) (trace Ψ o Z) := by
  obtain ⟨_,d,_,s,t⟩ := wall_lift u c
  obtain ⟨A,l,_,w,j⟩ := wall_lift u e
  have k : tsupport (r • A) ⊆ W := (tsupport_smul_subset_right (fun _ => r) A).trans w
  rw [← t,← j,← trace_smul,
    ← form_compact u d (show ContDiff ℝ 2 (r • A) from l.const_smul r) s k,
    ← form_compact u d l s w]
  exact reduced_smul u _ _ _

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
