/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOmission

/-! # All continuous transverse representatives are unique -/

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
variable {E : Submodule ℝ (Plane → ℝ)} {f₀ g₀ w : Plane → ℝ}
variable {d : ℝ × Space}


theorem face_speed (a : RegularMove Ψ) (h : FaceRegular o 2 f₀) :
    f₀ ∈ speeds Ψ o := by
  let B := fun z => f₀ z • movedNormal Ψ o z
  have b : ContDiff ℝ 2 B := h.1.smul ((a.normal_smooth o).of_le (by norm_num))
  have i (y z : Plane) (e : o.toTestFace.map y = o.toTestFace.map z) : B y = B z := by
    dsimp only [B]
    rw [h.2 _ _ e,movedNormal_descends Ψ o y z e]
  obtain ⟨V,c,_,_,r⟩ := a.trace o (n:=2) (by norm_num) b i isClosed_empty (empty_disjoint _)
  refine ⟨V,c,?_⟩
  funext y
  rw [trace,r]
  dsimp only [B]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,a.normal_unit,one_pow,mul_one]

theorem speed_iff (a : RegularMove Ψ) :
    f₀ ∈ speeds Ψ o ↔ FaceRegular o 2 f₀ :=
  ⟨fun h => ⟨speed_smooth a h,speed_single h⟩,face_speed a⟩

theorem periodic_face (o : CurvedFace) {g : Plane → ℝ}
    (d : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → g y = g z) : Periodic g := by
  constructor
  · intro x y
    exact d _ _ (by simpa using! o.emb.periodicTorus.torusMap_add_θ (x,y))
  intro x y
  exact d _ _ (by simpa using! o.emb.periodicTorus.torusMap_add_φ (x,y))

theorem pairing_unique (a : RegularMove Ψ) (cw : FaceRegular o 0 w)
    (k : ∀ y, 0 < w y) (f : FaceRegular o 0 f₀) (g : FaceRegular o 0 g₀)
    (h : ∀ t ∈ speeds Ψ o, pairingOn w f₀ t = pairingOn w g₀ t) :
    f₀ = g₀ := by
  let r := fun z => w z * (f₀ z - g₀ z) / o.area z
  have p (z) : o.area z ≠ 0 := (jac_positive o.toClockFace z).ne'
  have d : Continuous r := (cw.1.continuous.mul (f.1.continuous.sub g.1.continuous)).div
    (o.area_smooth (n:=1)).continuous p
  have m : Periodic r := by
    apply periodic_face o
    intro y z e
    dsimp only [r]
    rw [cw.2 _ _ e,f.2 _ _ e,g.2 _ _ e,o.descends o.area_periodic.first o.area_periodic.second _ _ e]
  have z : r = 0 := by
    apply weightedRow_test o d m
    intro t c i
    have j := h t (face_speed a ⟨c.of_le (by simp),o.descends i.first i.second⟩)
    rw [← sub_eq_zero] at j
    rw [← j,weightedRow,pairingOn,pairingOn]
    erw [← integral_sub (cell_integrable ((cw.1.continuous.mul f.1.continuous).mul c.continuous))
        (cell_integrable ((cw.1.continuous.mul g.1.continuous).mul c.continuous))]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [r,Pi.mul_apply]
    field_simp [p y]
  funext y
  have b := congrFun z y
  change w y * (f₀ y - g₀ y) / o.area y = 0 at b
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right (p y))).resolve_left
    (k y).ne')

include u

theorem weight_regular (γ : ℝ) : FaceRegular o 0 (strainWeight u γ) := by
  refine ⟨contDiff_zero.mpr (weight_cont u γ),?_⟩
  intro y z e
  dsimp only [strainWeight,movedPoint]
  rw [movedArea_descends Ψ o _ _ e,e]

theorem Represents.unique (k : ∀ y, 0 < ‖v.G (movedPoint Ψ o y)‖^2 + μ*q*γ)
    (f : FaceRegular o 0 f₀) (g : FaceRegular o 0 g₀)
    (s : Represents u Y γ f₀) (t : Represents u Y γ g₀) :
    f₀ = g₀ := by
  refine pairing_unique u.reg (weight_regular u γ)
    (fun y => mul_pos (u.reg.area_pos o y) (k y)) f g ?_
  intro z h
  rw [s z h,t z h]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
