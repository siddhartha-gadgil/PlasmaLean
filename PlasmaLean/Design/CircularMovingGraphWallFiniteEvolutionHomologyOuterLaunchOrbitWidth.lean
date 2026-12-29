/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitLine

/-! # Uniformly bounded widths force a common translation velocity -/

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


/-- Finite width in each direction, uniformly over the group orbit.
This is automatic for rigid groups, including screw motions. -/
def Widths (D : Set Space) (R : ℝ → Space ≃ₜ Space) :=
  ∀ n, ∃ M, ∀ s, altitude D R n s + altitude D R (-n) s ≤ M

theorem rigid_widths (k : IsCompact D) (j : D.Nonempty)
    (i : ∀ t, Isometry (R t)) : Widths D R := by
  intro n
  refine ⟨‖n‖ * Metric.diam D,fun s => ?_⟩
  obtain ⟨x,hx,e⟩ := altitude_max k j R n s
  obtain ⟨y,hy,d⟩ := altitude_max k j R (-n) s
  rw [e,d,inner_neg_left,← sub_eq_add_neg,← inner_sub_right]
  have h := Metric.dist_le_diam_of_mem k.isBounded hx hy
  rw [← (i s).dist_eq,dist_eq_norm] at h
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

def orbitSlope (D : Set Space) (R : ℝ → Space ≃ₜ Space) (n : Space) :=
  altitude D R n 1 - altitude D R n 0

structure StraightSupports (D : Set Space) (R : ℝ → Space ≃ₜ Space) : Prop where
  compact : IsCompact D
  exists_point : D.Nonempty
  line : ∀ n t, altitude D R n t = altitude D R n 0 + t * orbitSlope D R n

include u in
theorem orbit_line (a : Solution v H W μ p q ρ σ γ m I)
    (h : (0:ℝ) ∈ I) (r : I ∈ 𝓝[>] (0:ℝ)) (hm : μ ≠ 0)
    (c : AffineGroup R) (g : SurfaceHistory v m R)
    (b : Widths (frontier (core v.S v.w)) R) :
    StraightSupports (frontier (core v.S v.w)) R := by
  obtain ⟨k,j⟩ := compact_face u
  have d := orbit_chords u a h r hm c g
  refine ⟨k,j,fun n t => ?_⟩
  obtain ⟨M,l⟩ := b n
  exact (d n).line (d (-n)) l t

theorem StraightSupports.add (e : StraightSupports D R) (n m : Space) :
    orbitSlope D R (n+m) = orbitSlope D R n + orbitSlope D R m := by
  apply parallel_slopes (a:=altitude D R (n+m) 0) (b:=altitude D R n 0 + altitude D R m 0)
  intro t
  have h : altitude D R (n+m) t ≤ altitude D R n t + altitude D R m t := by
    apply altitude_le e.compact e.exists_point
    intro x hx
    rw [inner_add_left]
    exact add_le_add (le_altitude e.compact hx R n t) (le_altitude e.compact hx R m t)
  rw [e.line _ t,e.line n t,e.line m t] at h
  linarith only [h]

theorem StraightSupports.scale (e : StraightSupports D R) (n : Space) (t : ℝ) :
    orbitSlope D R (t • n) = t * orbitSlope D R n := by
  have j (n : Space) : orbitSlope D R (-n) = -orbitSlope D R n := by
    have l : orbitSlope D R 0 = 0 := by
      have i := e.add 0 0
      rw [zero_add] at i
      exact (add_eq_left.mp i.symm)
    exact eq_neg_of_add_eq_zero_left (by rw [← e.add,neg_add_cancel,l])
  suffices h : ∀ b : ℝ, 0 ≤ b → orbitSlope D R (b • n) = b * orbitSlope D R n by
    rcases le_total 0 t with i|i
    · exact h t i
    have l := h (-t) (neg_nonneg.mpr i)
    simpa [neg_smul,j] using l
  intro b p
  apply parallel_slopes (a:=altitude D R (b • n) 0) (b:=b * altitude D R n 0)
  intro s
  have h : altitude D R (b • n) s ≤ b * altitude D R n s := by
    apply altitude_le e.compact e.exists_point
    intro x hx
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (le_altitude e.compact hx R n s) p
  rw [e.line _ s,e.line n s] at h
  linarith only [h]

/-- A single vector simultaneously serves all directions. -/
theorem StraightSupports.vector (e : StraightSupports D R) :
    ∃ v : Space, ∀ n t, altitude D R n t = altitude D R n 0 + t * ⟪n,v⟫ := by
  let L : Space →ₗ[ℝ] ℝ := ⟨⟨orbitSlope D R,e.add⟩,fun t x => e.scale x t⟩
  let v := (InnerProductSpace.toDual ℝ Space).symm L.toContinuousLinearMap
  refine ⟨v,fun n t => ?_⟩
  rw [e.line _ t,real_inner_comm v n]
  exact congrArg (fun y => altitude D R n 0 + t*y)
    (InnerProductSpace.toDual_symm_apply (x:=n) (y:=L.toContinuousLinearMap)).symm

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
