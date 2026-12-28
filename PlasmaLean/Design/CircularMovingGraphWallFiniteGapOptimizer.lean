/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapIntegral

/-! # Reference representatives of the moving Hodge projection -/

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

structure Optimizer (D : Set Space) (B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (t : ℝ) (Z : Space → Space) : Prop where
  null : NullFlux D (Z-B)
  stationary : ∀ X, NullFlux D X → (∫ x in D, form R t x (Z x) (X x)) = 0
  least : ∀ X, NullFlux D (X-B) → normSq D R Z t ≤ normSq D R X t

theorem Optimizer.mem (z : Optimizer D B R t Z) (g : Side D B) :
    MemLp Z 2 (volume.restrict D) := by
  simpa only [sub_add_cancel] using z.null.mem.add (side_mem g)

theorem Optimizer.allowed (z : Optimizer D B R t Z) (g : Side D B) (w : Chart W V (R t)) :
    Allowed D (R t) B (pushField (R t) Z) :=
  (allowed_iff g w).mpr ⟨Z-B,z.null,by rw [add_sub_cancel]⟩

theorem NullFlux.invisible {X : Space → Space} (u : NullFlux D X) :
    Invisible D (u.mem.toLp X) := by
  intro A a
  rw [← u.test A a]
  exact integral_congr_ae (u.mem.coeFn_toLp.mono fun _ e => by simp only [e])

theorem NullFlux.orthogonal {y : ShellL2 D} (u : NullFlux D X)
    (o : ∀ z : ShellL2 D, Invisible D z → ⟪y,z⟫ = 0) : (∫ x in D, ⟪y x,X x⟫) = 0 := by
  rw [← o _ (NullFlux.invisible u),L2.inner_def]
  exact integral_congr_ae (u.mem.coeFn_toLp.mono fun _ e => by simp only [e])

theorem optimizer (g : Side D B) (w : Chart W V (R t)) :
    ∃ Z, Optimizer D B R t Z ∧ HarmonicField (R t '' D) (pushField (R t) Z) ∧
      ∀ Y, Allowed D (R t) B Y → normSq D R Z t ≤ Load.energy (R t '' D) Y := by
  obtain ⟨y,a,o,h⟩ := least_vacuum g w
  obtain ⟨X,n,e⟩ := (allowed_iff g w).mp a
  have l (Y) (u : Allowed D (R t) B Y) :
      normSq D R (B+X) t ≤ Load.energy (R t '' D) Y := by
    rw [← energy g.md w,e,(h Y u).1]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨B+X,⟨by rwa [add_sub_cancel_left],?_,?_⟩,?_,l⟩
  · intro U u
    rw [← form_integral g.md w,e]
    exact NullFlux.orthogonal (u.push g.cp g.md w.smooth w.backward) o
  · intro Y u
    rw [← energy g.md w Y]
    exact l _ ((allowed_iff g w).mpr ⟨Y-B,u,by rw [add_sub_cancel]⟩)
  · rw [e]
    exact ⟨fun _ c v => a.div g w c v,
      fun _ c v => curl_zero (moved_compact _ g.cp) o c v⟩

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
