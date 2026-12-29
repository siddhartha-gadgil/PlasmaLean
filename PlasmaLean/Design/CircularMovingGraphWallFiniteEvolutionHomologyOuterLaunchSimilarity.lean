/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRealized

/-! # The prescribed transverse strain for similarities -/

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


variable {A₀ : Matrix} {k : ℝ} {c : Space} {f₀ : Plane → ℝ}
namespace Similar

variable (a : Similar A₀ k)
include u a

/-- The pressure correction forced by a rigid or dilational surface
velocity has strictly positive pairing with the normal speed when
that speed is nonzero and the gas pressure is nonnegative. -/
theorem profile_floor (pm : 0 < μ) (pq : q ≤ p) (r : Represents u (spin A₀ c) γ f₀) :
    budget Ψ o (spin A₀ c) + 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) ≤
      pairingOn (strainWeight u γ) f₀ (trace Ψ o (spin A₀ c)) := by
  have m := spin_smooth A₀ c
  have b : ContDiff ℝ 1 (spin A₀ c) := m.of_le (by norm_num)
  obtain ⟨T,t⟩ := (u.stable _ _ _ _ (plasma_test b i o Ψ)).1.exists
  have y := response_floor u pm pq b m t γ
  have n := spin_response u a b c γ
  have zero (z : Plane) : mismatch v.G (spin A₀ c) A₀ c k (μ*q) γ (movedPoint Ψ o z) = 0 := by
    rw [mismatch,pressureRate,spin_gradient,sub_self,map_zero,add_zero,
      real_inner_comm (A₀ _),a _,a.spin_div]
    ring
  simp only [zero,zero_mul,integral_zero] at n
  rw [r _ (show trace Ψ o (spin A₀ c) ∈ speeds Ψ o from ⟨_,m,rfl⟩),
    form_diagonal u m,cost_eq u b t]
  linarith only [y,n]

theorem jet (c : Space)
    (pm : 0 < μ) (pq : q ≤ p) (p₀ : 0 < q)
    (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ)
    (d : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ f : Plane → ℝ, FaceRegular o 5 f ∧ Represents u (spin A₀ c) γ f ∧
      budget Ψ o (spin A₀ c) + 9*k^2*(μ*q)*γ*volume.real (core v.S v.w) ≤
        pairingOn (strainWeight u γ) f (trace Ψ o (spin A₀ c)) ∧
      (∀ Y : Space → Space, ContDiff ℝ 1 Y →
        EqOn Y (spin A₀ c) (range (Forms.torusMap v.S v.w)) →
          (Polarized u Y γ ↔ divergenceShift Ψ o Y (spin A₀ c) = f)) ∧
      ∃ X, SameTrace v H Ω W μ p q ρ σ γ X (spin A₀ c) ∧
        divergenceShift Ψ o X (spin A₀ c) = f ∧ Polarized u X γ ∧ Balanced u X X γ := by
  have l : ContDiff ℝ 14 (spin A₀ c) := A₀.contDiff.add contDiff_const
  have y := stretching u (φ:=fun _ => k) l (fun z => by rw [spin_gradient]; exact a)
  have j := zero_lt_one.trans pg
  obtain ⟨f,g,n,m,x⟩ := complete_jet u l (fun _ => by positivity)
    (by norm_num) le_rfl y d h pr ps pg
  exact ⟨f,g,n,profile_floor u a pm pq n,m,x⟩

end Similar

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
