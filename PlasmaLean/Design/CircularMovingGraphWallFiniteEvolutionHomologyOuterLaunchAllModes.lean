/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTraceRate

/-! # A simultaneous solution of all linearized pressure tests -/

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


variable {n : ℕ∞ω}

include u

/-- The only low-regularity term left after the vacuum calculation
is a single local magnetic stretching scalar. -/
theorem all_modes (c : ContDiff ℝ 14 V)
    (k : ∀ z, 0 < ‖v.G (movedPoint Ψ o z)‖^2 + μ*q*γ)
    (a : n ≤ 5) (s : ContDiff ℝ n (stretch u V)) :
    ∃! f : Plane → ℝ, FaceRegular o n f ∧ Represents u V γ f := by
  obtain ⟨f,d,r⟩ := free_reaction u c
  have b := normal_regular u a c s γ
  have e := weight_five u γ
  let g := (f - normalLoad u V γ) / strainWeight u γ
  have i (z : Plane) := (mul_pos (u.reg.area_pos o z) (k z)).ne'
  have l : FaceRegular o n g := by
    refine ⟨((d.1.of_le a).sub b.1).div (e.1.of_le a) i,?_⟩
    intro y z h
    dsimp only [g,Pi.div_apply,Pi.sub_apply]
    rw [d.2 _ _ h,b.2 _ _ h,e.2 _ _ h]
  have m : Represents u V γ g := by
    intro h p
    have q := speed_cont u.reg p
    rw [eq_sub_iff_add_eq.mpr (reaction_split u (c.of_le (by norm_num)) p γ).symm,
      r h p,pairingOn]
    erw [← integral_sub (cell_integrable (d.1.continuous.mul q))
      (cell_integrable (b.1.continuous.mul q))]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [g,Pi.div_apply,Pi.sub_apply,Pi.mul_apply]
    rw [mul_div_cancel₀ _ (show strainWeight u γ z ≠ 0 from i z),sub_mul]
  refine ⟨g,⟨l,m⟩,fun h q => ?_⟩
  exact Represents.unique u k ⟨q.1.1.of_le (by simp),q.1.2⟩
    ⟨l.1.of_le (by simp),l.2⟩ q.2 m

theorem all_modes_one (c : ContDiff ℝ 14 V)
    (k : ∀ z, 0 < ‖v.G (movedPoint Ψ o z)‖^2 + μ*q*γ) :
    ∃! f : Plane → ℝ, FaceRegular o 1 f ∧ Represents u V γ f :=
  all_modes u c k (by norm_num) (stretch_regular u (c.of_le (by norm_num)))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
