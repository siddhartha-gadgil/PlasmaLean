/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticRepair

/-! # Exact pressure matching for the corrected launch -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {B : ℝ → Plane → Space} {S : ℝ → Space ≃ₜ Space} {Y₀ : ℝ → Space → Space}


include u

theorem Ballistic.corrected_jacobian (h : Ballistic u Ω γ R Q P)
    (j : Correction Ψ o Q S (repair Ψ o Q d)) :
    ∀ᶠ t in 𝓝 (0:ℝ), materialDensity Ψ o S t = d t := by
  filter_upwards [j.frame] with t l
  funext z
  let x := movedPoint Ψ o z
  let n := movedNormal Ψ o z
  have f := h.collar.positive t x
  have a := invertible f
  have e : Material.J S t x = Material.J Q t x *
      (1 + ⟪n,(Material.F Q t x).inverse (repair Ψ o Q d t z)⟫) :=
    (congrArg (fun F : Matrix => F.det) (l z).2).trans (updated_det _ _ _ a)
  have i : (Material.F Q t x).inverse (repair Ψ o Q d t z) =
      deficit Ψ o Q d t z • n := by
    change (Material.F Q t x).inverse (deficit Ψ o Q d t z • Material.F Q t x n) = _
    rw [map_smul,a.inverse_apply_self]
  change (Material.J S t x)⁻¹ = _
  rw [e,i,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ‖n‖ = 1 from u.reg.normal_unit o z,one_pow,mul_one,deficit,add_sub_cancel]
  change (Material.J Q t x * ((Material.J Q t x)⁻¹ * (d t z)⁻¹))⁻¹ = _
  rw [mul_inv_cancel_left₀ f.ne',inv_inv]

theorem Ballistic.matching (h : Ballistic u Ω γ R Q P)
    (a : CollarMotion (shellCollar u Ω) W S) (k : DensityPath u R γ d)
    (j : Correction Ψ o Q S (repair Ψ o Q d)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Matching u Ω R S γ d (relativeColumn Ψ o R S) t := by
  have i : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, S t (movedPoint Ψ o z) = R t (movedPoint Ψ o z) := by
    filter_upwards [j.frame,h.trace u] with t l r z
    exact (l z).1.trans (r z)
  have b := motion_track u h.given a i
  filter_upwards [b,k.2,i,h.corrected_jacobian u j] with t p y q r
  exact ⟨h.given,a,p,y.2,q,determine_frame u h.given a q r⟩

theorem Ballistic.correct (h : Ballistic u Ω γ R Q P) (m : 0 < μ*q) (g : 0 < γ)
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ S d, CollarMotion (shellCollar u Ω) W S ∧ DensityPath u R γ d ∧
      Correction Ψ o Q S (repair Ψ o Q d) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Matching u Ω R S γ d (relativeColumn Ψ o R S) t := by
  obtain ⟨d,k⟩ := adiabatic_response u h.given m g
  obtain ⟨S,f,j⟩ := (h.admissible_repair u m g k).correct u a b h.collar
  exact ⟨S,d,f,k,j,h.matching u f k j⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
