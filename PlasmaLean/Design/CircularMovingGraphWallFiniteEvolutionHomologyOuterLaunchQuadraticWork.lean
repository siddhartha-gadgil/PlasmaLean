/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticGerm
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCurvatureSurface

/-! # Force the vacuum response from the moving images without matching labels -/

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


/-- Pressure measured at the spatial points of an independent smooth
clock. Material labels may slip tangentially. -/
def measured (_u : WallData v H μ p q b i o U J D W Ψ C)
    (R Q : ℝ → Space ≃ₜ Space) (γ t : ℝ) (z : Plane) :=
  pressure v.G Q (μ*q) γ t (R t (movedPoint Ψ o z))

theorem tracking (w : Solution v H W μ p q ρ σ γ m I)
    (a : SmoothClock W R) (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ)) (i : SurfaceHistory v m R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Track (core v.S v.w) W (R t) (m.gap t) := by
  obtain ⟨d,p,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ I ∧ m.gap t '' frontier (core v.S v.w) =
      R t '' frontier (core v.S v.w) from Eventually.and n i)
  filter_upwards [Ioo_mem_nhdsGT p] with t ht
  apply Outer.history (B:=displacement m.gap) v.dom.oo a.regular w.motion.gap
    (w.launch.2.2.trans a.initial.symm) a.admissible
  intro r hr
  rcases hr.1.eq_or_lt with e|e
  · rw [← e,zero_mul]
    exact ⟨w.motion.chart _ j,by rw [w.launch.2.2,a.initial]⟩
  have g := s (show r*t ∈ Ioo 0 d from
    ⟨mul_pos e ht.1,(mul_le_of_le_one_left ht.1.le hr.2).trans_lt ht.2⟩)
  exact ⟨w.motion.chart _ g.1,g.2⟩

include u

theorem pressure_identity (w : Solution v H W μ p q ρ σ γ m I) (a : SmoothClock W R)
    (l : t ∈ I) (k : Track (core v.S v.w) W (R t) (m.gap t)) :
    FiniteDensity u (R t) (signedLoad Ψ o R t (measured u R m.shell γ t)) := by
  obtain ⟨Y,b,g⟩ := w.equations t l
  intro U r Z c e
  have i := Track.static u k (a.admissible t) (w.motion.chart t l) b
  have v₀ := field_unique (outer_side u) r i
  obtain ⟨z,x⟩ := a.compose_test c e t
  have h := pressure_transport u w.motion l g (z.of_le (by norm_num)) x
    a.regular (fun y _ => a.pos t y) k.outer
  have d : chartWork (W \ core v.S v.w) (R t) U Z =
      ∫ y in m.gap t '' (W \ core v.S v.w), first (Z ∘ (R t).symm) Y 0 y := by
    rw [chartWork,← k.gap]
    apply integral_congr_ae
    filter_upwards [v₀] with y hy
    simp [first,total,hy]
  rw [d,h,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  simp only [areaRate,fluxPull,Pi.smul_apply',Pi.neg_apply,map_smul,
    real_inner_smul_left,signedLoad,trace,pulledTest,Function.comp_apply,
    Homeomorph.symm_apply_apply,measured,Material.J,Material.F]
  ring

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
