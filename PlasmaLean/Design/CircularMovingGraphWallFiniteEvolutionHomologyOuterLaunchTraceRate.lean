/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTransfer

/-! # Normal pressure balance for the full angular test space -/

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


include u

theorem reaction_split (c : ContDiff ℝ 1 V) {h : Plane → ℝ} (j : h ∈ speeds Ψ o) (γ : ℝ) :
    reaction u V (normalTest Ψ o h) =
      form u (trace Ψ o V) h - surfaceRate Ψ o v.G V h (μ*q) γ +
      ∫ z, normalLoad u V γ z * h z ∂cellMeasure := by
  have t : ContDiff ℝ 2 (normalTest Ψ o h) :=
    (speed_smooth u.reg j).smul ((u.reg.normal_smooth o).of_le (by norm_num))
  have m (y z : Plane) (e : o.toTestFace.map y = o.toTestFace.map z) :
      normalTest Ψ o h y = normalTest Ψ o h z := by
    rw [normalTest,normalTest,speed_single j _ _ e,movedNormal_descends Ψ o _ _ e]
  obtain ⟨Z,d,_,_,k⟩ := u.reg.trace o (n:=2) (by norm_num) t m isClosed_empty (empty_disjoint _)
  have e : trace Ψ o Z = h := by
    funext z
    rw [trace,k,tested_normal u.reg]
  have a := traction_response u c c d.continuous (μ*q) γ
  rw [e] at a
  have y : (∫ z, normalLoad u V γ z * h z ∂cellMeasure) =
      sheet Ψ o (tractionRate v.G V V (μ*q) γ) Z := by
    rw [sheet,Outer.Affine.flux_rate u.reg]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [normalLoad,areaRate]
    rw [k,normalTest,map_smul,real_inner_smul_left]
    ring
  rw [y,← a,sub_sub_eq_add_sub,sub_add_cancel,reaction]
  simp only [tested_normal u.reg]
  congr 1
  rw [sheet,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [areaRate]
  rw [k,tractionRate,tractionRate,zero_pressure,zero_pressure]

/-- Only the material data in an arbitrarily small neighborhood of the
sheet matter. In particular an affine field need not preserve the wall. -/
theorem free_reaction (c : ContDiff ℝ 14 V) :
    ∃ f : Plane → ℝ, FaceRegular o 5 f ∧
      ∀ h ∈ speeds Ψ o, reaction u V (normalTest Ψ o h) = ∫ z, f z * h z ∂cellMeasure := by
  obtain ⟨χ,d,_,b,j⟩ := Drift.cutoff_exists v.dom.co u.wall.op u.gap
  let Y := χ • V
  have a : ContDiff ℝ 14 Y := (d.of_le (by norm_num)).smul c
  have t : EqOn Y 0 Wᶜ := wall_zero ((tsupport_smul_subset_left χ V).trans b)
  have m (z : Plane) : Y =ᶠ[𝓝 (movedPoint Ψ o z)] V := by
    have i : movedPoint Ψ o z ∈ closure (core v.S v.w) :=
      frontier_subset_closure (by rw [u.last,← Faces.last u]; exact mem_range_self z)
    filter_upwards [j _ i] with y hy
    change χ y • V y = _
    rw [hy,one_smul]
  have i : trace Ψ o Y = trace Ψ o V := by
    funext z
    rw [trace,trace,(m z).self_of_nhds]
  obtain ⟨f,w,k⟩ := reaction_five u a t
  refine ⟨f,w,fun h s => ?_⟩
  rw [← k h s,reaction,reaction,i]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [tractionRate,tractionRate,zero_pressure,zero_pressure,fieldDiv,fieldDiv,
    (m z).fderiv_eq,(m z).self_of_nhds]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
