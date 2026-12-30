/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPoint

/-! # Pointed limits of the actual smooth particle data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mollifier Column
variable {τ β c e K₀ Rₘ C K D : ℝ} {v : Device τ β} {u : Traces v} {J : Gaps u}
    {z : Zone v.a c 1} {w Λ : ℕ → ℝ} {b : ℕ → Space}
    {S : ℕ → Space → Space →ₗ[ℝ] Space} {m : Means}

theorem radial_seed (pw : ∀ n, 0 < w n) (pl : ∀ n, 0 < Λ n)
    (large : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (corr : ∀ n, Correction J (w n/Λ n) K₀ (S n))
    (a : ∀ n, Profile J z e (w n) (Λ n) Rₘ C K D (S n))
    (h : Tendsto (fun n => means J (w n) (Λ n) (b n)) atTop (𝓝 m))
    (pc : 0 < C) (pe : 0 < e) :
    ∃ f : Species.Seed (charges e),
      (∀ i, ContDiff ℝ 1 (fun p => f.val (i,p))) ∧
      (∀ i x y, ‖x‖ = ‖y‖ → f.val (i,x) = f.val (i,y)) ∧
      (∀ y, y.2 ∉ closedBall (0:Space) Rₘ → f.val y = 0) ∧
      (∀ y, f.val y ≤ C*K) ∧
      ∀ x y, Tendsto (fun n =>
        launch z e (J.state (w n) (Λ n) (S n)) (b n+x,y)) atTop (𝓝 (f.val y)) := by
  obtain ⟨i,hp⟩ := means_range pw h
  obtain ⟨f,id,sm,inv⟩ := seed_exists z pe (cold_range i) hp
  have lim (x : Space) (y : Species.Momentum) : Tendsto (fun n =>
      launch z e (J.state (w n) (Λ n) (S n)) (b n+x,y)) atTop (𝓝 (f.val y)) := by
    have t := means_translate pw large h x
    rw [id]
    rcases i.1.eq_or_lt with g|g
    · obtain ⟨B,_,j⟩ := pressure_bounds J
      have le := le_of_tendsto_of_tendsto (blend_limit h) (h.fst_nhds.const_mul B)
        (Eventually.of_forall fun n => (j (pw n) _ _).2)
      rw [← g,mul_zero] at le
      have eq : ((calibrated z).profile e (cold m.1) (blend m) 0 0).val y = 0 := by
        rcases y with ⟨i,y⟩
        rw [isotropic_formula]
        simp [Mixture.number,Moments.count,thirdTrace,le_antisymm le hp]
      rw [eq]
      exact edge_limit pw pc a t g.symm y
    exact gas_limit pw pl large thin corr t g z pe y
  refine ⟨f,sm,inv,?_,?_,lim⟩
  · intro y hy
    refine tendsto_nhds_unique (lim 0 y)
      (tendsto_const_nhds.congr (fun n => Eq.symm ?_))
    exact by_contra fun g => hy (mem_closedBall_zero_iff.mpr
      (((a n).data.support _ g).2))
  intro y
  exact le_of_tendsto (lim 0 y) (Eventually.of_forall fun n => ((a n).data.cap _).2)

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
