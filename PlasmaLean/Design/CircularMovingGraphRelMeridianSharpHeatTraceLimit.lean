/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceJoint

/-! # An approximation criterion for continuous sharp traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


variable {Y : Type} [TopologicalSpace Y] {S : Set Y} {F G : ℝ → Y → ℝ}

/-- Continuous approximants independent of all sufficiently small widths. -/
def Approximable (S : Set Y) (F : ℝ → Y → ℝ) : Prop :=
  ∀ e > (0:ℝ), ∃ g : Y → ℝ, ContinuousOn g S ∧
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ y ∈ S, |F b y - g y| ≤ e

def traceOf (F : ℝ → Y → ℝ) (y : Y) := limUnder (𝓝[>] (0:ℝ)) (fun b => F b y)

theorem Approximable.tendsto (u : Approximable S F) {y : Y} (hy : y ∈ S) :
    Tendsto (fun b => F b y) (𝓝[>] (0:ℝ)) (𝓝 (traceOf F y)) := by
  have k : Cauchy (Filter.map (fun b => F b y) (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro e pe
    obtain ⟨g,_,h⟩ := u (e/3) (by positivity)
    refine ⟨closedBall (g y) (e/3),?_,?_⟩
    · rw [Filter.mem_map]
      exact h.mono (fun b a => mem_closedBall.mpr (by rw [Real.dist_eq]; exact a y hy))
    intro x hx z hz
    have q := mem_closedBall.mp hx
    have r := mem_closedBall.mp hz
    rw [dist_comm z] at r
    exact (dist_triangle _ (g y) _).trans_lt (by linarith)
  obtain ⟨x,hx⟩ := CompleteSpace.complete k
  have l : Tendsto (fun b => F b y) (𝓝[>] (0:ℝ)) (𝓝 x) := hx
  rwa [traceOf,l.limUnder_eq]

theorem Approximable.bound (u : Approximable S F) {g : Y → ℝ} {e : ℝ}
    (h : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ y ∈ S, |F b y - g y| ≤ e) :
    ∀ y ∈ S, |traceOf F y - g y| ≤ e :=
  fun y hy => le_of_tendsto ((u.tendsto hy).sub_const (g y)).abs
    (h.mono fun _ p => p y hy)

theorem Approximable.uniform (u : Approximable S F) :
    TendstoUniformlyOn F (traceOf F) (𝓝[>] 0) S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e pe
  obtain ⟨g,_,h⟩ := u (e/3) (by positivity)
  filter_upwards [h] with b hb y hy
  rw [Real.dist_eq]
  have l := hb y hy
  rw [abs_sub_comm] at l
  exact (abs_sub_le _ (g y) _).trans_lt (by linarith [u.bound h y hy])

theorem Approximable.continuous (u : Approximable S F) :
    ContinuousOn (traceOf F) S := by
  have m (n : ℕ) : 0 < (1:ℝ)/(n+1) := by positivity
  choose g c h using fun n => u _ (m n)
  have l : TendstoUniformlyOn g (traceOf F) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e pe
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const pe] with n hn y hy
    rw [Real.dist_eq]
    exact (u.bound (h n) y hy).trans_lt hn
  exact l.continuousOn (Eventually.of_forall c).frequently

theorem Approximable.of_close (k : ∀ e > (0:ℝ), ∃ G, Approximable S G ∧
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ y ∈ S, |F b y - G b y| ≤ e) :
    Approximable S F := by
  intro e pe
  obtain ⟨G,a,h⟩ := k (e/2) (by positivity)
  obtain ⟨g,c,q⟩ := a (e/2) (by positivity)
  refine ⟨g,c,?_⟩
  filter_upwards [h,q] with b l r y hy
  exact (abs_sub_le _ (G b y) _).trans ((add_le_add (l y hy) (r y hy)).trans_eq (add_halves e))


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
