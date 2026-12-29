/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticTilt

/-! # Supported straight launch paths with genuinely changing sheet image -/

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


def Straight (Q : ℝ → Space ≃ₜ Space) (X : Space → Space) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, Q t x = x + t • X x

theorem Straight.velocity (a : Straight Q X) :
    Material.velocity Q 0 = X := by
  ext1 x
  have j : HasDerivAt (fun t => x + t • X x) (X x) (0:ℝ) := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (X x)).const_add x)
  exact (j.congr_of_eventuallyEq (a.mono fun _ h => h x)).deriv

theorem Straight.zero (a : Straight Q X) : Material.acceleration Q 0 = 0 := by
  ext1 x
  have h : (fun t => Material.velocity Q t x) =ᶠ[𝓝 (0:ℝ)] fun _ => X x := by
    filter_upwards [Eventually.eventually_nhds a] with t i
    have j : HasDerivAt (fun s => x + s • X x) (X x) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (X x)).const_add x)
    exact (j.congr_of_eventuallyEq (i.mono fun _ e => e x)).deriv
  exact ((hasDerivAt_const (0:ℝ) (X x)).congr_of_eventuallyEq h).deriv

theorem straight_clock (c : ContDiff ℝ 14 X) (k : HasCompactSupport X)
    (w : tsupport X ⊆ W) :
    ∃ R, SmoothClock W R ∧ Straight R X := by
  let A : ℝ → Space → Space := fun t => t • X
  have d : ContDiff ℝ 14 (Function.uncurry A) := contDiff_fst.smul (c.comp contDiff_snd)
  obtain ⟨Q,j,i⟩ := chart_path k w w (d.of_le (by norm_num)) (zero_smul ℝ _)
    (fun t => tsupport_smul_subset_right (fun _ => t) X)
  obtain ⟨δ,p,h⟩ := Metric.eventually_nhds_iff.mp i
  obtain ⟨θ,s,l,m⟩ := scalar_clock (half_pos p)
  let R := fun t => Q (θ t)
  have r (t x) : R t x = x + A (θ t) x := h (by
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (l t).trans_lt (half_lt_self p)) x
  refine ⟨R,⟨?_,?_,fun t => ⟨_,j.chart (θ t)⟩⟩,?_⟩
  · rw [show R 0 = Q 0 by simp [R,m.self_of_nhds] ]
    exact j.initial
  · simp_rw [r]
    exact contDiff_snd.add (d.comp ((s.comp contDiff_fst).prodMk contDiff_snd))
  filter_upwards [m] with t ht x
  rw [r,ht]
  rfl

variable {e : Plane}

include u

theorem swing_clock (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ R X e, SmoothClock W R ∧ Straight R X ∧ ContDiff ℝ 14 X ∧
      HasCompactSupport X ∧ tsupport X ⊆ shellCollar u Ω ∧ Swings Ψ o X e := by
  obtain ⟨X,e,c,k,w,g⟩ := spatial_moment u a b
  obtain ⟨R,d,f⟩ := straight_clock c k (fun _ h => (w h).1.2)
  exact ⟨R,X,e,d,f,c,k,w,g⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
