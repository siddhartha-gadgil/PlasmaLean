/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticObserve

/-! # A necessary logarithmic curvature signal for ballistic outer motion -/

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
variable {L₀ : ℝ × Space → ℝ}


include u

theorem transfer_determinant (h : VacuumLaw u R P) (r : SmoothClock W R)
    (w : Solution v H W μ p q ρ σ γ m I) (hm : μ ≠ 0)
    (c : Cubic m.shell) (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ))
    (i : SurfaceHistory v m R) (z : Plane)
    (f : Material.velocity m.shell 0 (movedPoint Ψ o z) =
      Material.velocity R 0 (movedPoint Ψ o z))
    (g : acceleration R 0 (movedPoint Ψ o z) = 0) :
    determinant (fun t => P t z) = determinant (surfaceLoad u m.shell γ z) := by
  obtain ⟨L,b⟩ := h.lift u
  have l := fixed_label_jet u h b r z g
  have p := outer_jet u w j hm c z
  obtain ⟨e₁,e₂⟩ := vacuum_jet u h b r w hm c j n i z
  rw [drift,f,sub_self] at e₁ e₂
  rw [determinant,determinant,l.slope,l.twice.deriv,p.value,p.slope,p.twice.deriv,e₁,e₂,h.initial]

theorem strict_signal (h : VacuumLaw u R P) (r : SmoothClock W R)
    (pm : 0 < μ) (pq : q ≤ p) (p₀ : 0 < q)
    (w : Solution v H W μ p q ρ σ γ m I) (c : Cubic m.shell) (j : 0 ∈ I)
    (n : I ∈ 𝓝[>] (0:ℝ)) (hn : IsPreconnected I)
    (i : SurfaceHistory v m R) (e : EqOn (Material.velocity m.shell 0)
      (Outer.Affine.change a) (range (Forms.torusMap v.S v.w)))
    (f : EqOn (Material.velocity R 0) (Outer.Affine.change a)
      (range (Forms.torusMap v.S v.w)))
    (g : EqOn (acceleration R 0) 0 (range (Forms.torusMap v.S v.w))) (l : a ≠ 0) :
    ∃ z, 0 < determinant (fun t => P t z) := by
  obtain ⟨t,ht,d⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ I from n)
    self_mem_nhdsWithin).exists
  have a := strict_pressure u pm pq p₀ w j hn ⟨0,j,t,ht,(show 0 < t from d).ne⟩ c e l
  obtain ⟨z,b⟩ := a
  rw [← u.last] at e f g
  exact ⟨z,b.trans_eq (transfer_determinant u h r w pm.ne' c j n i z
    ((e (mem_range_self z)).trans (f (mem_range_self z)).symm) (g (mem_range_self z))).symm⟩

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
