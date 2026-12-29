/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTripleRotate

/-! # Velocity coincidence at maximizing triples with independently prescribed probes -/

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

namespace Triple

open Envelope

variable {D : Set Space} {P : Space ≃ₜ Space} {Q : ℝ → Space ≃ₜ Space}
    {x y : Space} {v : Labels} {z : Probe} {t : ℝ}



/-- A right germ of congruent images. No time regularity of the
observed isometries is required. -/
def Rigid (D : Set Space) (Q : ℝ → Space ≃ₜ Space) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P : Space ≃ₜ Space, Isometry P ∧ Q t '' D = P '' D

theorem Rigid.average (b : Rigid D Q) (e : Q 0 = Homeomorph.refl _) (r : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ z in closedBall (0:Probe) r, topValue (domain D) (sum (cost Q)) t z) =
      ∫ z in closedBall (0:Probe) r, topValue (domain D) (sum (cost Q)) 0 z := by
  filter_upwards [b] with t ht
  obtain ⟨P,j,g⟩ := ht
  obtain ⟨L,h⟩ := orthogonal j
  rw [← rotate_integral L]
  exact integral_congr_ae (Eventually.of_forall (rotate_value e h g))

theorem Rigid.maximal (b : Rigid D Q) (e : Q 0 = Homeomorph.refl _)
    (k : IsCompact D) (j : D.Nonempty) (c : Regular Q)
    (a : EqOn (acceleration Q 0) 0 D) (z : Probe) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ w ∈ D,
      Material.velocity Q 0 x = Material.velocity Q 0 y ∧
      Material.velocity Q 0 x = Material.velocity Q 0 w ∧
      (∀ u ∈ D, ‖u-w-z.1‖^2 ≤ ‖x-w-z.1‖^2) ∧
      (∀ u ∈ D, ‖u-w-z.2‖^2 ≤ ‖y-w-z.2‖^2) := by
  let r := ‖z‖ + 1
  have q : z ∈ interior (closedBall (0:Probe) r) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds_of_mem
      (show z ∈ ball (0:Probe) r by simp [mem_ball,r]))
  have l := family k j c a
  obtain ⟨⟨x,y,w⟩,v,h,g⟩ := l.witness (isCompact_closedBall _ _) (b.average e r) q
  have hx : x ∈ D := v.1
  have hy : y ∈ D := v.2.1
  have hw : w ∈ D := v.2.2
  rw [gain a v] at g
  have p : Material.velocity Q 0 x = Material.velocity Q 0 w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [g,sq_nonneg ‖Material.velocity Q 0 y - Material.velocity Q 0 w‖]
  have i : Material.velocity Q 0 y = Material.velocity Q 0 w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [g,sq_nonneg ‖Material.velocity Q 0 x - Material.velocity Q 0 w‖]
  refine ⟨x,hx,y,hy,w,hw,p.trans i.symm,p,?_,?_⟩
  · intro u hu
    have f := (l.le 0 z (show (u,y,w) ∈ domain D from ⟨hu,hy,hw⟩)).trans_eq h.symm
    simpa only [sum,cost,e,Homeomorph.refl_apply,id_eq,add_le_add_iff_right] using f
  intro u hu
  have f := (l.le 0 z (show (x,u,w) ∈ domain D from ⟨hx,hu,hw⟩)).trans_eq h.symm
  simpa only [sum,cost,e,Homeomorph.refl_apply,id_eq,add_le_add_iff_left] using f

end Triple

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
