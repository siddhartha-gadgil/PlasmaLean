/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStationaryLift

/-! # Tangential stationarity at a finite chart -/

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


variable {Φ : Space ≃ₜ Space} {E : Set Space} {B : Space → Space}

def afterChart (R : ℝ → Space ≃ₜ Space) (Φ : Space ≃ₜ Space) (s : ℝ) :=
  (R s).trans Φ

theorem static_value (b : Side D B) (g : Chart W V Φ) (s : Gap.Static D B Φ Y) :
    Gap.minimum D B Φ = Load.energy (Φ '' D) Y := by
  obtain ⟨Z,z,rfl⟩ := s.reference (R:=fun _ => Φ) (t:=0) b g
  exact (z.value b g).trans (Gap.energy b.md g Z).symm

namespace Sliding
variable (a : Sliding E W R) (g : Chart W V Φ)
include a g

theorem after_chart (s : ℝ) : Chart W (displacement (afterChart R Φ) s) (afterChart R Φ s) :=
  compose_chart (a.charts s) g

theorem after_regular : Regular (afterChart R Φ) := g.smooth.comp a.reg

omit g in
theorem after_initial (Φ : Space ≃ₜ Space) : afterChart R Φ 0 = Φ := by
  rw [afterChart,a.base]
  ext1 x
  rfl

theorem after_velocity : spatialVelocity (afterChart R Φ) 0 =
    (fun x => fderiv ℝ Φ x (Material.velocity R 0 x)) ∘ Φ.symm := by
  have j (x : Space) : Material.velocity (afterChart R Φ) 0 x =
      fderiv ℝ Φ x (Material.velocity R 0 x) := by
    have t := (((g.smooth.differentiable (by norm_num)) (R 0 x)).hasFDerivAt.comp_hasDerivAt
      0 (rate_R a.reg 0 x)).deriv
    change Material.velocity (afterChart R Φ) 0 x = _ at t
    rw [a.base] at t
    exact t
  rw [spatialVelocity,a.after_initial]
  exact funext (fun x => j _)

theorem after_track (p : IsOpen E) :
    ∀ᶠ s in 𝓝 (0:ℝ), Track E W (afterChart R Φ s) Φ := by
  obtain ⟨δ,d,h⟩ := Metric.eventually_nhds_iff.mp a.face
  filter_upwards [ball_mem_nhds (0:ℝ) d] with s hs
  let Q := fun t : ℝ => afterChart R Φ ((1-t)*s)
  have c : Regular Q := (a.after_regular g).comp
    (((contDiff_const.sub contDiff_fst).mul contDiff_const).prodMk contDiff_snd)
  have z : Q 0 = afterChart R Φ s := by simp [Q]
  have y : Q 1 = Φ := by simpa [Q] using a.after_initial Φ
  apply track_of_path p c z y
  intro t ht
  have i := a.after_chart g ((1-t)*s)
  have k : (1-t)*s ∈ ball (0:ℝ) δ := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans_lt
      (by simpa [mem_ball] using hs)
  refine ⟨i.fixed,i.keep,?_⟩
  change (Φ ∘ R _) '' frontier E = (Φ ∘ R s) '' frontier E
  rw [image_comp,image_comp,h k,h hs]

end Sliding

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
