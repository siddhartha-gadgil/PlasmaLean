/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFinitePair

/-! # The exact finite vacuum traction law on the corrected shell -/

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


variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

structure Matching (u : WallData v H μ p q b i o U J D W Ψ C)
    (Ω : Set Space) (R Q : ℝ → Space ≃ₜ Space) (γ : ℝ)
    (d : ℝ → Plane → ℝ) (T : ℝ → Plane → Space) (t : ℝ) : Prop where
  given : SmoothClock W R
  collar : CollarMotion (shellCollar u Ω) W Q
  track : Track (core v.S v.w) W (Q t) (R t)
  density : Response u R γ t (d t)
  values : ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y)
  frame : ∀ y, Material.F Q t (movedPoint Ψ o y) = Material.F R t (movedPoint Ψ o y) +
    InnerProductSpace.rankOne ℝ (columnChange Ψ o R d T t y) (movedNormal Ψ o y)

include u

theorem Matching.jac (s : Matching u Ω R Q γ d T t) (y : Plane) :
    Material.J Q t (movedPoint Ψ o y) = (d t y)⁻¹ := by
  rw [Material.J,s.frame,column_det u s.given]

theorem Matching.vacuum (s : Matching u Ω R Q γ d T t)
    (h : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (Q t) Y) :
    Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R t) Y := by
  obtain ⟨Y₀,k⟩ := chart_vacuum (outer_side u) (s.given.admissible t)
  have n := Track.static u s.track (s.collar.chart t) (s.given.admissible t) k
  have e := field_unique (outer_side u) h n
  rw [s.track.gap] at e
  refine ⟨⟨k.flux.1.ae_eq e.symm,fun A j => ?_⟩,fun X j => ?_⟩
  · refine Eq.trans ?_ (k.flux.2 A j)
    apply integral_congr_ae
    filter_upwards [e] with x ex
    rw [ex]
  refine Eq.trans ?_ (k.orth X j)
  apply integral_congr_ae
  filter_upwards [e] with x ex
  rw [ex]

theorem Matching.work (s : Matching u Ω R Q γ d T t)
    (h : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (Q t) Y)
    (c : ContDiff ℝ 2 Z) (w : EqOn Z 0 Wᶜ) :
    (∫ y in Q t '' (W \ core v.S v.w), first Z Y 0 y) =
      movedFlux Ψ o (fluxPull (Q t) ((-pressure v.G Q (μ*q) γ t) • Z)) := by
  have z : ContDiff ℝ 2 (Z ∘ R t) := c.comp (s.given.admissible t).smooth
  have j : EqOn (Z ∘ R t) 0 Wᶜ := by
    intro x hx
    rw [Function.comp_apply,(s.given.admissible t).fixed hx]
    exact w hx
  have r := s.density.2.2 Y (s.vacuum u h) _ z j
  rw [chartWork,Function.comp_assoc,Homeomorph.self_comp_symm,Function.comp_id] at r
  rw [s.track.gap,r,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  exact shear_pair u s.given s.collar (s.values y) (s.frame y) (s.jac u y) Z

theorem match_path (a : SmoothClock W R) (p₀ : 0 < μ*q) (g : 0 < γ)
    (r : SlipData o T) (e : IsOpen Ω) (m : frontier (core v.S v.w) ⊆ Ω) :
    ∃ Q d, CollarMotion (shellCollar u Ω) W Q ∧ d 0 = 1 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧
      Matching u Ω R Q γ d T t := by
  obtain ⟨d,z,h⟩ := adiabatic_response u a p₀ g
  have i := smooth_change u a r z h
  obtain ⟨Q,b,f⟩ := prescribed_path u a i.1 i.2 e m
  have j := motion_track u a b (f.mono fun _ k y => (k y).1)
  refine ⟨Q,d,b,z,?_⟩
  filter_upwards [h,f,j] with t ht ft jt
  exact ⟨ht.1,a,b,jt,ht.2,fun y => (ft y).1,fun y => (ft y).2⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
