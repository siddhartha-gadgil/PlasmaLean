/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAcceleration

/-! # Both plasma particles and the outer material interface start with zero acceleration -/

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


theorem launch_test (z : Launch m)
    (c : ContDiff ℝ 1 X) (d : ContDiff ℝ 1 Z)
    (j : EqOn X Z (range (Forms.torusMap v.R v.z)))
    (k : EqOn Z 0 (range (Forms.torusMap v.S v.w))) : Test v W m 0 X Z 0 := by
  refine ⟨fun _ _ => c.contDiffAt,fun _ _ => d.contDiffAt,
    fun _ _ => contDiffAt_const,?_,?_,fun _ _ => rfl⟩
  · intro a
    exact ⟨0,by rw [map_zero,z.2.2,Homeomorph.refl_apply,id_eq,j (mem_range_self a),sub_self]⟩
  intro a
  exact ⟨0,by rw [map_zero,z.2.2,Homeomorph.refl_apply,id_eq,k (mem_range_self a),sub_self]⟩

include u

/-- At a launch from equilibrium, the material velocities need not
vanish, but the momenta determine the accelerations at every label. -/
theorem start_acceleration (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (hm : μ ≠ 0) :
    EqOn (acceleration m.inner 0) 0 (closure (core v.R v.z)) ∧
    EqOn (acceleration m.shell 0) 0 (closure (OpenShell v)) := by
  obtain ⟨_,_,w⟩ := a.equations 0 h
  constructor
  · apply acceleration_of_weak (p:=p) (γ:=γ) v.dom.oi Subset.rfl (inner_side v)
      a.motion.inner a.launch.1 (mul_ne_zero hm a.innerMass.ne')
    intro X c _ r
    have e : EqOn X 0 (range (Forms.torusMap v.R v.z)) :=
      fun x hx => image_eq_zero_of_notMem_tsupport (show x ∉ tsupport X from
        fun g => pathComponentIn_subset (r g) hx)
    have y := w X 0 0 (launch_test a.launch c contDiff_const e (fun _ _ => rfl))
    simp only [a.launch.1,Homeomorph.refl_apply,image_id] at y
    simpa [spatialWork,first,fieldDiv,divOp] using y
  · apply acceleration_of_weak (p:=q) (γ:=γ) (D:=core v.S v.w \ core v.R v.z) (v.dom.oo.sdiff isClosed_closure)
      (fun x hx => ⟨hx.1,fun j => hx.2 (subset_closure j)⟩) (middle_side u)
      a.motion.shell a.launch.2.1 (mul_ne_zero hm a.shellMass.ne')
    intro Z c _ r
    have e : EqOn Z 0 (range (Forms.torusMap v.R v.z)) :=
      fun x hx => image_eq_zero_of_notMem_tsupport (show x ∉ tsupport Z from
        fun g => (r g).2 ((Faces.first u).subset hx).1)
    have d : EqOn Z 0 (range (Forms.torusMap v.S v.w)) :=
      fun x hx => image_eq_zero_of_notMem_tsupport (show x ∉ tsupport Z from
        fun g => pathComponentIn_subset (r g).1 hx)
    have y := w 0 Z 0 (launch_test a.launch contDiff_const c e.symm d)
    simp only [a.launch.2.1,Homeomorph.refl_apply,image_id] at y
    simpa [spatialWork,first,fieldDiv,divOp] using y

theorem outer_closure (y : Plane) : movedPoint Ψ o y ∈ closure (OpenShell v) := by
  rw [u.last]
  refine closure_sdiff ⟨((Faces.last u).subset (mem_range_self y)).1,?_⟩
  rw [closure_closure]
  exact fun h => pathComponentIn_subset (v.nested h) (mem_range_self y)

theorem outer_acceleration (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (hm : μ ≠ 0) (y : Plane) :
    acceleration m.shell 0 (movedPoint Ψ o y) = 0 :=
  (start_acceleration u a h hm).2 (outer_closure u y)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
