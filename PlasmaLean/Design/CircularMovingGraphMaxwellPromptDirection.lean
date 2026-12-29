/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptPair
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptRegular

/-! # Directional response of two launch sheets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

/-- A purely magnetic launch with distributional divergence zero and
the indicated two contributions to the weak gradient. -/
structure Data (U : State) (B : Space → Space) (i o : Face) : Prop where
  state : ∀ᵐ x, U x = magnetic (B x)
  sol : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0
  mem : MemLp B 2 volume
  bound : ∃ M, 0 ≤ M ∧ RegularBound B M
  grad : Gradients B i.F o.F i.grad o.grad

variable {U : State} {B : Space → Space} {A : ℝ → Space → Space} {i o : Face}

theorem Data.control (d : Data U B i o) (a : Tests A) :
    ∃ D : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) 1, ∀ θ,
      ‖slope B (A t) (s*t) θ‖ ≤ D := by
  obtain ⟨M,p,b⟩ := d.bound
  obtain ⟨f,h,e⟩ := bulk_control a p b
  obtain ⟨X,u⟩ := i.face_bound a
  obtain ⟨Y,v⟩ := o.face_bound a
  refine ⟨Y+X+∫ x, f x,fun t ht s hs θ => ?_⟩
  rw [(split a d.mem d.grad ht.1 s θ).2]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (v t ht s θ) (u t ht s θ))) ?_)
  exact norm_integral_le_of_norm_le h (e t ht s hs θ)

theorem Data.direction (d : Data U B i o) (a : Tests A)
    (l : i.Traces A) (r : o.Traces A) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (θ : Ray) :
    Tendsto (fun t => slope B (A t) (s*t) θ + slope B (A t) (s*t) (-θ))
      (𝓝[>] 0) (𝓝 (o.loss θ + i.loss θ)) := by
  obtain ⟨M,p,b⟩ := d.bound
  have z := ((Face.face_limit a r hs.1 θ).add
    (Face.face_limit a l hs.1 θ)).sub (bulk_limit a d.mem d.grad p b hs θ)
  rw [sub_zero] at z
  refine z.congr' ?_
  filter_upwards [short_time] with t ht
  rw [(split a d.mem d.grad ht.1 s θ).2,(split a d.mem d.grad ht.1 s (-θ)).2]
  ring

theorem radial_int (d : Data U B i o) (a : Tests A) {t : ℝ} (p : 0 < t) (θ : Ray) :
    Integrable (fun s => slope B (A t) (s*t) θ) (volume.restrict (Ioc (0:ℝ) 1)) := by
  have c : ContDiff ℝ 1 (A t) := (a.smooth t p).of_le (by simp)
  have h := (slope_continuous c (a.compact t p) d.mem).comp
    (show Continuous (fun s : ℝ => (s*t,θ)) by fun_prop)
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
