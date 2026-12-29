/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyLaunch

/-! # Uniform global estimates for spatial derivatives on a full energy sublevel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Limit.Family

variable (g : Limit.Family A f T C)

/-- The first four coordinate derivatives of the actual solution are
the limits of the corresponding grid derivatives. -/
theorem actual_jet (i : ι) (h : w.length ≤ 4) (p : |t| < T) :
    jet (g.solution t) i w = g.value i w t := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have k : w.length ≤ 3 := by simp at h; omega
    funext x
    change fderiv ℝ (jet (g.solution t) i w) x (coordVec a) = _
    rw [ih (by omega),(g.spatial i k p x).fderiv,grad,gradient_coord]

theorem value_bound (i : ι) (h : w.length ≤ 5) (p : |t| < T) (x : Space) :
    |g.value i w t x| ≤ C := by
  apply le_of_tendsto (g.point i h p x).abs
  filter_upwards [g.grid,node_inside tendsto_id (R := fun _ => t)
    tendsto_const_nhds p] with z u k
  exact u.bound _ k w h i x

end Limit.Family

/-- The same spacetime Lipschitz bound holds for all coordinate
derivatives through order four. -/
structure UniformJets (u : ℝ → Profile ι) (T C : ℝ) : Prop where
  bound : ∀ t, |t| < T → ∀ i, ∀ w : Word, w.length ≤ 4 →
    ∀ x, |jet (u t) i w x| ≤ C
  lip : ∀ t, |t| < T → ∀ s, |s| < T → ∀ i, ∀ w : Word, w.length ≤ 4 →
    ∀ x y, |jet (u t) i w x - jet (u s) i w y| ≤ C*|t-s| + 3*C*‖x-y‖

theorem Limit.Family.uniform (g : Limit.Family A f T C) :
    UniformJets g.solution T C := by
  constructor
  · intro t p i w h x
    rw [g.actual_jet i h p]
    exact g.value_bound i (by omega) p x
  · intro t p s q i w h x y
    rw [g.actual_jet i h p,g.actual_jet i h q]
    exact g.value_estimate i h p q x y

theorem UniformJets.displacement {u : ℝ → Profile ι} (b : UniformJets u T C)
    (s : Solves A f T u) (p : |t| < T) (i : ι) (h : w.length ≤ 4) (x : Space) :
    |jet (u t) i w x - jet f i w x| ≤ C*|t| := by
  have e := b.lip t p 0 (by simpa using (abs_nonneg t).trans_lt p) i w h x x
  simpa only [s.initial,sub_zero,sub_self,norm_zero,mul_zero,add_zero] using e

theorem Advance.local_uniform (e : Advance A (energy ν)) (a : Localized A) (R : ℝ) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∀ f : Sublevel ν R,
      ∃ u, Solves A f.val T u ∧ UniformJets u T C := by
  obtain ⟨T,p,C,q,⟨g⟩⟩ := e.common a R
  exact ⟨T,p,C,q,fun f => ⟨_,(g f).solves a,(g f).uniform⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
