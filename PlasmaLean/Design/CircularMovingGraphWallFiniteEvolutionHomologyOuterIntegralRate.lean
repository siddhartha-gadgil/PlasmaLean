/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterExterior

/-! # Time differentiation on a compactly supported measure -/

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

namespace Slip

open Outer.Affine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] {K : Set E} {t : ℝ}
    {Y : ℝ → E → ℝ}
variable {d : ℝ × Space}


def dt (Y : ℝ → E → ℝ) (t : ℝ) (x : E) := fderiv ℝ (Function.uncurry Y) (t,x) (1,0)

omit [MeasurableSpace E] [BorelSpace E] in
theorem section_rate {x : E} (c : ContDiffAt ℝ 1 (Function.uncurry Y) (t,x)) :
    HasDerivAt (fun s => Y s x) (dt Y t x) t :=
  (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (l := Function.uncurry Y)
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

omit [MeasurableSpace E] [BorelSpace E] in
theorem nearby (k : IsCompact K) (h : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry Y) (t,x)) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry Y) (s,x) := by
  let Ω := {z | ContDiffAt ℝ 1 (Function.uncurry Y) z}
  have o : IsOpen Ω :=
    isOpen_iff_mem_nhds.mpr fun _ hz => ContDiffAt.eventually hz (by simp)
  have a : {t} ×ˢ K ⊆ Ω := by
    rintro ⟨s,x⟩ ⟨rfl : s = t,hx⟩
    exact h x hx
  obtain ⟨U,W,u,_,p,l,sub⟩ := generalized_tube_lemma isCompact_singleton k o a
  filter_upwards [u.mem_nhds (p (mem_singleton t))] with s hs
  exact fun _ hx => sub ⟨hs,l hx⟩

theorem parametric (k : IsCompact K) (v : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry Y) (t,x)) :
    HasDerivAt (fun s => ∫ x, Y s x ∂ν) (∫ x, dt Y t x ∂ν) t ∧
      ContinuousAt (fun s => ∫ x, dt Y s x ∂ν) t := by
  obtain ⟨r,pr,j⟩ := nhds_basis_closedBall.mem_iff.mp (nearby k h)
  have q : closedBall t r ∈ 𝓝 t := closedBall_mem_nhds _ pr
  have d (s) (hs : s ∈ closedBall t r) (x) (hx : x ∈ K) :
      ContDiffAt ℝ 1 (Function.uncurry Y) (s,x) := j hs x hx
  have c (s) (hs : s ∈ closedBall t r) (x) (hx : x ∈ K) :
      ContinuousAt (Function.uncurry (dt Y)) (s,x) :=
    ((d _ hs _ hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have p : ContinuousOn (Function.uncurry (dt Y)) (closedBall t r ×ˢ K) :=
    fun _ hz => (c _ hz.1 _ hz.2).continuousWithinAt
  obtain ⟨B,b⟩ := ((isCompact_closedBall t r).prod k).exists_bound_of_continuousOn p
  have g {f : ℝ → E → ℝ} {s : ℝ}
      (l : ∀ x ∈ K, ContinuousAt (Function.uncurry f) (s,x)) : Integrable (f s) ν := by
    have y : ContinuousOn (f s) K := fun x hx =>
      ((l _ hx).comp (x:=x) (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    rw [← Measure.restrict_eq_self_of_ae_mem v]
    exact y.integrableOn_compact k
  have i : t ∈ closedBall t r := mem_closedBall_self pr.le
  have m : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (dt Y s) ν :=
    (eventually_mem_set.mpr q).mono fun _ hs => (g (c _ hs)).aestronglyMeasurable
  constructor
  · refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=Y) (F':=dt Y)
      (bound:=fun _ => B) q ?_ (g (fun _ hx => (h _ hx).continuousAt))
        (g (c _ i)).aestronglyMeasurable ?_ (integrable_const B) ?_).2
    · filter_upwards [q] with s hs
      exact (g (f:=Y) (s:=s) (fun _ hx => (d s hs _ hx).continuousAt)).aestronglyMeasurable
    · exact v.mono fun x hx s hs => b (s,x) ⟨hs,hx⟩
    exact v.mono fun x hx s hs => section_rate (d s hs x hx)
  refine continuousAt_of_dominated m ?_ (integrable_const B) ?_
  · filter_upwards [q] with s hs
    exact v.mono fun x hx => b (s,x) ⟨hs,hx⟩
  filter_upwards [v] with x hx
  have y := (c t i x hx).comp (x:=t)
    (show ContinuousAt (fun s => (s,x)) t from (continuous_id.prodMk continuous_const).continuousAt)
  exact y

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
