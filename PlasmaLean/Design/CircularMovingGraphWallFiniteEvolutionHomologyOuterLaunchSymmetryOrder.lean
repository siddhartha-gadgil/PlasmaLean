/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSymmetrySpin

/-! # The hull is monotone along an outward rotational generator -/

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

namespace Symmetry

open Triple
open scoped InnerProductSpace

variable {D : Set Space} {Q R : ℝ → Space ≃ₜ Space}
    {x y w n c : Space} {t s : ℝ} {A : Space →L[ℝ] Space} {V : Space → Space}


theorem isometric_onto (k : IsCompact D) (i : Isometry V) (h : MapsTo V D D) :
    V '' D = D := by
  refine Subset.antisymm h.image_subset (fun x hx => ?_)
  let y := fun n : ℕ => V^[n] x
  obtain ⟨a,_,φ,m,d⟩ := k.tendsto_subseq (x:=y) (fun n => h.iterate n hx)
  have v (n : ℕ) : Isometry V^[n] := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact ih.comp i
  have l := ((d.comp (tendsto_add_atTop_nat 1)).dist d)
  rw [dist_self] at l
  let b := fun n => φ (n+1) - φ n
  have r (n : ℕ) : dist (y (b n)) x = dist (y (φ (n+1))) (y (φ n)) := by
    rw [← (v (φ n)).dist_eq]
    unfold y
    rw [← Function.iterate_add_apply,Nat.add_sub_cancel' (m.monotone (Nat.le_succ n))]
  have t : Tendsto (fun n => y (b n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [r]
    exact l
  apply (k.image i.continuous).isClosed.mem_of_tendsto t
  refine Eventually.of_forall (fun n => ?_)
  obtain ⟨q,z⟩ := Nat.exists_eq_succ_of_ne_zero
    (show b n ≠ 0 from (Nat.sub_pos_of_lt (m (Nat.lt_succ_self n))).ne')
  exact ⟨y q,h.iterate q hx,by simp only [y,z,Function.iterate_succ_apply']⟩

theorem spin_projection (A : Space →L[ℝ] Space) (c n x : Space) (t : ℝ) :
    ⟪n,spin A c t x⟫ =
      ⟪(turn A t).adjoint n,x⟫ + ⟪n,spin A c t 0⟫ := by
  change ⟪n,spinMap A c t x⟫ = _ + ⟪n,spinMap A c t 0⟫
  simp only [spinMap,ContinuousLinearMap.adjoint_inner_left,map_sub,map_zero,
    inner_add_right,inner_sub_right,inner_zero_right]
  ring

theorem Outgoing.level (b : Outgoing D (fun x => A (x-c)))
    (k : IsCompact D) (n : Space) : Monotone (altitude D (spin A c) n) := by
  have d : Continuous (fun p : ℝ × Space => ⟪n,spin A c p.1 p.2⟫) :=
    continuous_const.inner (spin_continuous A c)
  apply monotone_support (k.continuous_sSup (f:=fun t x => ⟪n,spin A c t x⟫) d)
  intro t
  obtain ⟨x,⟨hx,m⟩,g⟩ := b ((turn A t).adjoint n)
  rw [ContinuousLinearMap.adjoint_inner_left] at g
  refine ⟨fun s => ⟪n,spin A c s x⟫,_,g,
    dot_rate n ((turn_rate A (x-c) t).add_const c),?_,le_altitude k hx (spin A c) n⟩
  apply le_antisymm (le_altitude k hx _ _ _)
  apply altitude_le k ⟨x,hx⟩
  intro y hy
  rw [spin_projection,spin_projection A c n x]
  exact add_le_add_left (m y hy) _

end Symmetry

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
