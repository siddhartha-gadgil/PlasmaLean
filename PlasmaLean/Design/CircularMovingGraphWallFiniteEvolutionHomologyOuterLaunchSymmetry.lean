/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCurlPair

/-! # Reciprocity of the exterior response at every smooth test -/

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


theorem div_comp (L K : Matrix) : divOp (L.comp K) = divOp (K.comp L) := by
  rw [← trace_eq_div,← trace_eq_div,TauCeti.traceCLM_apply,TauCeti.traceCLM_apply]
  exact LinearMap.trace_mul_comm ℝ L.toLinearMap K.toLinearMap

theorem tangent_reciprocal (b : Space) (p : ℝ) (L K : Matrix) :
    Material.contract (stressRate b p L) K = Material.contract (stressRate b p K) L := by
  rw [tangent_law,tangent_law,div_comp K L,inner_sub_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_comm (L b) (K b)]
  ring

theorem vacuum_reciprocal {B : Space → Space} (h : Side D B)
    (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z) :
    vacuumRate h c e = vacuumRate h e c := by
  rw [vacuumRate,vacuumRate,real_inner_comm (hidden h e),materialPair,materialPair]
  congr 1
  exact setIntegral_congr_fun h.md (fun _ _ => tangent_reciprocal _ _ _ _)

include u

theorem traction_reciprocal (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z)
    (k : HasCompactSupport V) (p γ : ℝ) :
    sheet Ψ o (tractionRate v.G 0 V p γ) Z =
      sheet Ψ o (tractionRate v.G 0 Z p γ) V := by
  obtain ⟨Ω,o₀,s,r⟩ := (middle_side u).ext
  obtain ⟨B,d,_,j⟩ := cut_regular (middle_side u).cp o₀ s (by norm_num : (1:ℕ∞ω) ≤ 2) r
  let Y := fun x => Fields.cross (WallPath.total B p x • V x) (Z x)
  have g : ContDiff ℝ 1 Y :=
    (crossBilinear.contDiff.comp ((total_smooth d p).smul c)).clm_apply e
  have b : HasCompactSupport Y := k.mono fun x hx h =>
    hx (by simp [Y,show V x = 0 from h,Fields.cross,crossProduct])
  rw [← sub_eq_zero,← curl_flux u g b,sheet,sheet,Outer.Affine.flux_rate u.reg,
    Outer.Affine.flux_rate u.reg,Outer.Affine.flux_rate u.reg,
    ← integral_sub (traction_int u (X:=0) contDiff_const c e.continuous p γ)
      (traction_int u (X:=0) contDiff_const e c.continuous p γ)]
  apply integral_congr_ae
  filter_upwards with z
  have h := (Faces.last u).subset (mem_range_self z)
  have l := j _ (((shell_face v.dom.oi v.dom.oo v.nested).subset h).1)
  rw [areaRate,areaRate,areaRate,← mul_sub,← inner_sub_left,u.last]
  dsimp only [Y]
  rw [← traction_curl d (c.differentiable one_ne_zero _) (e.differentiable one_ne_zero _) p γ,
    static_formula,static_formula,static_formula,static_formula,
    WallPath.total,WallPath.total,l.self_of_nhds,l.fderiv_eq]

/-- The common ambient pressure has been removed. This gives the
response appearing in the equation for the Eulerian pressure rate. -/
def reduced (u : WallData v H μ p q b i o U J D W Ψ C)
    (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z) :=
  vacuumRate (outer_side u) c e - sheet Ψ o (tractionRate v.G 0 V (μ*q) 2) Z

theorem reduced_symm (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z)
    (k : HasCompactSupport V) : reduced u c e = reduced u e c := by
  rw [reduced,reduced,vacuum_reciprocal,traction_reciprocal u c e k]

theorem reduced_eq (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z)
    (γ : ℝ) : reduced u c e =
      vacuumRate (outer_side u) c e - sheet Ψ o (tractionRate v.G 0 V (μ*q) γ) Z := by
  rw [reduced,sheet,sheet]
  congr 2
  funext x
  rw [static_formula,static_formula]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
