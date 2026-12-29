/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticSmooth
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticLaunch

/-! # Selecting the transverse column to fit both measured pressure rates -/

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


variable {e : Plane}

theorem direction_single (a : RegularMove Ψ) (o : CurvedFace) (e : Plane) :
    Single o (fun z => fderiv ℝ (movedPoint Ψ o) z e) := by
  intro y z h
  obtain ⟨m,n,rfl⟩ := o.emb.injective y z h
  let w := (2*π*(m:ℝ),2*π*(n:ℝ))
  have r : (fun z => movedPoint Ψ o (z+w)) = movedPoint Ψ o := by
    funext z
    exact congrArg Ψ (periodic_add_int o.emb.periodicTorus.torusMap_add_θ
      o.emb.periodicTorus.torusMap_add_φ z m n)
  have c := (a.point_smooth o).differentiable (by norm_num) (y+w)
  have j : fderiv ℝ (movedPoint Ψ o) y = fderiv ℝ (movedPoint Ψ o) (y+w) := by
    conv_lhs => rw [← r]
    exact (c.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜:=ℝ) y).add_const w)).fderiv
  exact congrArg (fun A : Plane →L[ℝ] Space => A e) j

/-- Complete pressure compatibility of the launch map at one label,
under the necessary vanishing of initial acceleration. -/
def Fits (_u : WallData v H μ p q b i o U J D W Ψ C) (γ : ℝ) (P : ℝ → Plane → ℝ)
    (z : Plane) (A : Matrix) :=
  let B := v.G (movedPoint Ψ o z)
  Two (fun t => P t z) (‖B‖^2/2+μ*q) (linear (μ*q) γ B A) (curvature (μ*q) γ B A)

include u

theorem choose_column (h : VacuumLaw u R P) (a : SmoothClock W R)
    (c : ContDiff ℝ 14 X) (f : Swings Ψ o X e) (p : 0 < μ*q) (l : 0 < γ) :
    ∃ B : Plane → Space, ContDiff ℝ 3 B ∧ Single o B ∧ ∀ z, Fits u γ P z
      (adjust (fderiv ℝ X (movedPoint Ψ o z)) (movedNormal Ψ o z) (B z)) := by
  let A := fun z => fderiv ℝ X (movedPoint Ψ o z)
  let B := v.G ∘ movedPoint Ψ o
  let N := movedNormal Ψ o
  let T := fun z => fderiv ℝ (movedPoint Ψ o) z e
  let v₀ := fun z => column (μ*q) γ (B z) (A z) (N z) (T z) (firstRate P z) (secondRate P z)
  have g : ContDiff ℝ 4 (movedPoint Ψ o) := (u.reg.point_smooth o).of_le (by norm_num)
  have i : ContDiff ℝ 3 A := (c.fderiv_right (by norm_num)).comp (g.of_le (by norm_num))
  have j : ContDiff ℝ 3 T := (g.fderiv_right (by norm_num)).clm_apply contDiff_const
  have m (z) : ‖B z‖^2+μ*q*γ ≠ 0 := by positivity
  have d (z) : ⟪A z (T z),N z⟫ ≠ 0 := (f.2 z).ne'
  obtain ⟨r,s⟩ := h.rate_regular u a
  refine ⟨v₀,smooth_column i ((field_five u).of_le (by norm_num))
    ((u.reg.normal_smooth o).of_le (by norm_num)) j r.1 s.1 m d,?_,?_⟩
  · intro y z k
    have q : movedPoint Ψ o y = movedPoint Ψ o z := congrArg Ψ k
    have t : T y = T z := direction_single u.reg o e y z k
    simp only [v₀,B,Function.comp_apply,A,N,q,t,movedNormal_descends Ψ o _ _ k,
      r.2 _ _ k,s.2 _ _ k]
  intro z
  have b : ⟪B z,N z⟫ = 0 := by
    unfold B N
    rw [Function.comp_apply,u.last]
    apply u.reg.tangent_perp o (congrFun u.last) z
    rw [v.trace₃]
    exact v.tangent₃ z
  have t : ⟪T z,N z⟫ = 0 := u.reg.tangent_perp o (K:=movedPoint Ψ o)
    (fun _ => rfl) z ⟨_,rfl⟩
  obtain ⟨_,j,k⟩ := column_exact (u.reg.normal_unit _ _) b (m z) t (d z)
    (firstRate P z) (secondRate P z)
  change Two (fun t => P t z) _ (linear _ _ (B z) (adjust (A z) (N z) (v₀ z)))
    (curvature _ _ (B z) (adjust (A z) (N z) (v₀ z)))
  rw [show linear _ _ (B z) _ = _ from j,show curvature _ _ (B z) _ = _ from k,← h.initial z]
  exact Twice (h.path u z)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
