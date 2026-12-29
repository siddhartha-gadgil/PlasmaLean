/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyJoint

/-! # Identification of the limiting jets by uniqueness -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

open Limit

variable {Ω ι : Type} [Fintype ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
variable {R T C t s : ℝ} {x y : Space} {f : Profile ι} {w : Word}

namespace Batch

variable {F : Ω → Profile ι} (G : ∀ o, Limit.Family A (F o) T C) (p : Ultrafilter Ω)

theorem solves (a : Localized A) (pt : 0 < T) (hf : Tendsto F p.toFilter (𝓝 f)) :
    Solves A f T (solution G p) := by
  refine ⟨solution_initial G p pt hf,fun _ ht => smooth G p a ht,?_⟩
  intro t ht x i
  change deriv (fun s => value G p i [] s x) t = _
  rw [(time G p a i ht x).deriv]
  unfold rate flux data
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  change A b i j x (solution G p t x) * value G p j [b] t x =
    A b i j x (solution G p t x) * fderiv ℝ (value G p j [] t) x (coordVec b)
  rw [(spatial G p j (w := []) (by simp) ht x).fderiv,grad,Limit.gradient_coord]

theorem actual_jet (i : ι) (h : w.length ≤ 4) (q : |t| < T) :
    jet (solution G p t) i w = value G p i w t := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have k : w.length ≤ 3 := by simp at h; omega
    funext x
    change fderiv ℝ (jet (solution G p t) i w) x (coordVec a) = _
    rw [ih (by omega),(spatial G p i k q x).fderiv,grad,Limit.gradient_coord]

theorem converge {α : Type*} {l : Filter α} {H : α → Ω} {R : α → ℝ} {X : α → Space}
    (a : Symmetric A ν) (hf : Tendsto F p.toFilter (𝓝 f))
    {u : ℝ → Profile ι} (s : Solves A f T u)
    (i : ι) (hw : w.length ≤ 4) (ht : |t| < T)
    (hh : Tendsto H l p.toFilter) (r : Tendsto R l (𝓝 t)) (y : Tendsto X l (𝓝 x)) :
    Tendsto (fun z => jet ((G (H z)).solution (R z)) i w (X z)) l (𝓝 (jet (u t) i w x)) := by
  have d := solves G p a.toLocalized ((abs_nonneg t).trans_lt ht) hf
  rw [Solves.unique a s d ht ht,actual_jet G p i hw ht]
  refine (joint G p i hw ht hh r y).congr' ?_
  filter_upwards [r.abs.eventually (gt_mem_nhds ht)] with z hz
  exact congrFun ((G (H z)).actual_jet i hw hz).symm (X z)

end Batch

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
