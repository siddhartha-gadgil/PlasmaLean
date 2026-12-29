/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchLift
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAll

/-! # The vacuum work on its own lift equals the exact exterior cost -/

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
variable {d : ℝ × Space}


theorem projected_energy {B : Space → Space} (s : Side D B) (c : ContDiff ℝ 1 V) :
    Load.energy D (frozen V B) - ⟪hidden s c,hidden s c⟫ =
      Load.energy D (project D ((frozen_mem s c).toLp _)) := by
  have n (X : ShellL2 D) : Load.energy D X = ‖X‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Load.energy,real_inner_self_eq_norm_sq]
  let m := frozen_mem s c
  have l : Load.energy D (frozen V B) = ‖m.toLp _‖^2 := by
    rw [← n]
    exact integral_congr_ae (m.coeFn_toLp.symm.mono fun _ e => by dsimp only; rw [e])
  rw [l,n,real_inner_self_eq_norm_sq]
  exact projected_split _

include u

theorem projected_response (c : ContDiff ℝ 1 V) (s : tsupport V ⊆ W) :
    WallResponse v H W (trace Ψ o V)
      (project _ ((frozen_mem (outer_side u) c).toLp _)) := by
  let B := H + v.correction.Y
  obtain ⟨_,vac,sub,ej⟩ := u.pressure.2.2.1
  have a : WallMotion i o Ψ W (trace Ψ i V) (trace Ψ o V) V V V :=
    ⟨c,c,c,s,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have g : Solves (W \ core v.S v.w)
      (fun A => -facePair (Forms.torusMap v.S v.w) B (trace Ψ o V) A) (frozen V B) :=
    ⟨frozen_mem (outer_side u) c,fun _ ca => vacuum_work v u.ref u.axis u.reg u.last u.outer
      u.wall.op u.wall.cp u.wall.inside u.gap vac sub ej a ca⟩
  exact (g.minimum (outer_side u).cp).1

theorem vacuum_diagonal (c : ContDiff ℝ 2 V) (s : tsupport V ⊆ W)
    (d : ContDiff ℝ 1 V) :
    vacuumRate (outer_side u) d d - movedFlux Ψ o (endFlux V v.G (μ*q)) =
      vacuumCost Ψ o v H W (trace Ψ o V)
        (project _ ((frozen_mem (outer_side u) d).toLp _)) := by
  have k : HasCompactSupport V :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (s.trans subset_closure)
  have sw := u.gap
  have r := ((outer_side u).variations c k 0).2
  rw (occs := .pos [1]) [← u.outer] at r
  rw [← u.outer,← Ψ.image_closure] at sw
  have a := r.outer u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co
    u.wall.op sw k s
  have g := (wall_jump u c (f:=trace Ψ i V) (g:=trace Ψ o V)
    (fun _ => rfl) (fun _ => rfl)).2.2.2
  have h : materialPair (W \ core v.S v.w) (H+v.correction.Y) V V 0 =
      volumeRate (W \ core v.S v.w) (H+v.correction.Y) V 0 := rfl
  rw [vacuumRate,h,volume_form (outer_side u) c,residual,a,
    vacuumCost,← projected_energy (outer_side u) d,← g]
  ring

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
