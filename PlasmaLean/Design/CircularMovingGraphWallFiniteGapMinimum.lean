/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapEstimate
public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapFixed

/-! # Time derivative of the minimum vacuum energy at fixed periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

/-- The infimum runs over physical fields on the current domain. -/
def minimum (D : Set Space) (B : Space → Space) (Φ : Space ≃ₜ Space) :=
  sInf {e | ∃ Y, Allowed D Φ B Y ∧ Load.energy (Φ '' D) Y = e}

theorem Optimizer.value (z : Optimizer D B R t Z) (g : Side D B) (w : Chart W V (R t)) :
    minimum D B (R t) = normSq D R Z t := by
  obtain ⟨Y,y,_,l⟩ := optimizer g w
  apply IsLeast.csInf_eq
  refine ⟨⟨_,z.allowed g w,energy g.md w Z⟩,?_⟩
  rintro _ ⟨U,u,rfl⟩
  exact (y.least _ z.null).antisymm (z.least _ y.null) ▸ l U u

variable {S : Set ℝ} {A : ℝ → Space → Space}

/-- No time-regularity of the Hodge representative is needed. -/
theorem minimum_rate (g : Side D B) (w : ∀ s ∈ S, Chart W (A s) (R s))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (ht : t ∈ S) (z : Optimizer D B R t Z) :
    HasDerivWithinAt (fun s => minimum D B (R s)) (2 * power D Z R 0 0 0 0 t) S t := by
  obtain ⟨I,n,k,r,p⟩ := interval (t:=t) g.cp c fun x _ => positive (w t ht) x
  obtain ⟨m,hm,b⟩ := lower g.cp k c p
  obtain ⟨L,_,h⟩ := upper g.cp k c p
  refine envelope (L:=L^2/m * Load.energy D Z) (z.value g (w t ht))
    (normSq_rate g.cp g.md c (w t ht) (z.mem g)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds n,self_mem_nhdsWithin] with s hs u
  obtain ⟨Y,y,_,_⟩ := optimizer g (w s u)
  rw [y.value g (w s u)]
  exact ⟨y.least Z z.null,estimate g (w t ht) (w s u) c p r (mem_of_mem_nhds n)
    hs hm (b s hs) h z y⟩

theorem harmonic_rate (g : Side D B) (w : ∀ s ∈ S, Chart W (A s) (R s))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2)) (ht : t ∈ S) :
    ∃ Z, Optimizer D B R t Z ∧ HarmonicField (R t '' D) (pushField (R t) Z) ∧
      Allowed D (R t) B (pushField (R t) Z) ∧
      minimum D B (R t) = Load.energy (R t '' D) (pushField (R t) Z) ∧
      HasDerivWithinAt (fun s => minimum D B (R s)) (2 * power D Z R 0 0 0 0 t) S t := by
  obtain ⟨Z,z,h,_⟩ := optimizer g (w t ht)
  exact ⟨Z,z,h,z.allowed g (w t ht),(z.value g (w t ht)).trans
    (energy g.md (w t ht) Z).symm,minimum_rate g w c ht z⟩

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
