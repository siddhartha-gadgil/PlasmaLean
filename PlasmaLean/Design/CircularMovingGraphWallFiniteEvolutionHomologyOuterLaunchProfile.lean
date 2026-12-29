/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMatch

/-! # A sufficient transverse strain for the full differentiated balance -/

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


/-- The regularity of a single-valued function in the face coordinates. -/
def FaceRegular (o : CurvedFace) (n : ℕ∞ω) (f : Plane → ℝ) :=
  ContDiff ℝ n f ∧ ∀ y z, o.toTestFace.map y = o.toTestFace.map z → f y = f z

def Represents (u : WallData v H μ p q b i o U J D W Ψ C)
    (Y : Space → Space) (γ : ℝ) (f : Plane → ℝ) :=
  ∀ g ∈ speeds Ψ o, pairingOn (strainWeight u γ) f g =
    form u (trace Ψ o Y) g - surfaceRate Ψ o v.G Y g (μ*q) γ

include u

theorem rate_shift (c : ContDiff ℝ 1 X) (d : ContDiff ℝ 1 Y)
    (a : EqOn X Y (range (Forms.torusMap v.S v.w)))
    (f : Continuous f₀) (g : Continuous g₀)
    (h : ∀ z, fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z) = f₀ z)
    (γ : ℝ) :
    surfaceRate Ψ o v.G X g₀ (μ*q) γ = surfaceRate Ψ o v.G Y g₀ (μ*q) γ +
      pairingOn (strainWeight u γ) f₀ g₀ := by
  have t := cell_integrable (((u.reg.area_smooth o).continuous.mul (pressure_cont u d γ)).mul g)
  have s := cell_integrable (((weight_cont u γ).mul f).mul g)
  change _ = pairingOn (movedArea Ψ o) (pressureLabel u Y γ) g₀ + _
  erw [pairingOn,pairingOn,← integral_add t s]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Pi.mul_apply,pressureLabel,strainWeight]
  rw [pressure_shift u c d a 0 (μ*q) γ z,h z]
  ring

theorem polarized_shift (c : ContDiff ℝ 1 X) (d : ContDiff ℝ 1 Y)
    (a : EqOn X Y (range (Forms.torusMap v.S v.w))) (f : Continuous f₀)
    (h : ∀ z, fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z) = f₀ z)
    (γ : ℝ) :
    Polarized u X γ ↔ Represents u Y γ f₀ := by
  constructor
  · intro p g s
    obtain ⟨Z,e,rfl⟩ := speed_lift s
    have r := p Z e
    rw [trace_agrees u a,rate_shift u c d a f (trace_cont u.reg o e.continuous) h] at r
    linarith only [r]
  intro p Z e
  rw [trace_agrees u a,rate_shift u c d a f (trace_cont u.reg o e.continuous) h,
    p _ (show trace Ψ o Z ∈ speeds Ψ o from ⟨Z,e,rfl⟩)]
  ring

theorem jet_profile (c : ContDiff ℝ 2 Y) (s : FaceRegular o 2 f₀)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      (∀ z, fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z) = f₀ z) ∧
      ∀ g ∈ speeds Ψ o, surfaceRate Ψ o v.G X g (μ*q) γ =
        surfaceRate Ψ o v.G Y g (μ*q) γ + pairingOn (strainWeight u γ) f₀ g := by
  let B := fun z => f₀ z • movedNormal Ψ o z
  have b : ContDiff ℝ 2 B := s.1.smul ((u.reg.normal_smooth o).of_le (by norm_num))
  have i (y z : Plane) (e : o.toTestFace.map y = o.toTestFace.map z) : B y = B z := by
    dsimp only [B]
    rw [s.2 _ _ e,movedNormal_descends Ψ o y z e]
  obtain ⟨X,k,r,l,j,d⟩ := realize_jet u c B b i a h
  have g (z) : fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z) = f₀ z := by
    have e := normal_entry u (k.of_le (by norm_num)) (c.of_le (by norm_num)) j z
    dsimp only at e
    rw [← u.last,d,inner_add_left,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow,
      one_smul,add_sub_cancel_left] at e
    rw [e]
    dsimp only [B]
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow,mul_one]
  refine ⟨X,⟨k,r,l,j,unrestricted u pr ps pg k r (fun _ t => (l t).1.2)⟩,g,?_⟩
  exact fun _ t => rate_shift u (k.of_le (by norm_num)) (c.of_le (by norm_num))
    j s.1.continuous (speed_cont u.reg t) g γ

/-- A regular representing density yields a first jet compatible with
every independent weak test, in an arbitrarily thin launch collar. -/
theorem sufficient_jet (c : ContDiff ℝ 2 Y)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (s : FaceRegular o 2 f₀) (m : Represents u Y γ f₀) :
    ∃ X, SameTrace v H Ω W μ p q ρ σ γ X Y ∧
      (∀ z, fieldDiv X (movedPoint Ψ o z) - fieldDiv Y (movedPoint Ψ o z) = f₀ z) ∧
      Polarized u X γ ∧ Balanced u X X γ := by
  obtain ⟨X,d,g,_⟩ := jet_profile u c s a h pr ps pg
  have x : ContDiff ℝ 1 X := d.smooth.of_le (by norm_num)
  have p := (polarized_shift u x (c.of_le (by norm_num)) d.agrees s.1.continuous g γ).mpr m
  have b : tsupport X ⊆ W := fun _ t => (d.support t).1.2
  exact ⟨X,d,g,p,(polarized_iff u x d.smooth (wall_zero b) rfl).mp p⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
