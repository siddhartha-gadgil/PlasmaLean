/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialMatch

/-! # Exact local kinetics outside the exceptional set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction (Parameters)
open Pulse.Exterior

variable {s : Finset Space} {U E : Set Space} {d : ℝ} {g : Space → Space → ℝ}
    {a : Preparation} {sensor : Sensors} {P : Parameters} {T L : ℝ}
    {Y : Space → Pulse.Exterior.Profile} {V : Space → ℝ → Cell}

theorem Patches.one (h : Patches s U d E g)
    (w : ∀ z ∈ U, ∃ j ∈ s, z ∈ ball j d) {z : Space} (u : z ∉ E)
    {j : Space} (m : j ∈ s) (n : g j z ≠ 0) : g j z = 1 := by
  have i := h.inside _ m (subset_tsupport _ n)
  obtain ⟨b,l,v⟩ := h.plateau z i.1 u (w z i.1)
  have eq : j = b := pairwiseDisjoint_iff.mp h.separate m l
    ⟨z,subset_tsupport _ n,subset_tsupport _ (ne_of_eq_of_ne v one_ne_zero)⟩
  exact eq.symm ▸ v

theorem Patches.matches (h : Patches s U d E g)
    (r : ∀ j, ReferenceCell a sensor P T L (Y j) (V j))
    (w : ∀ z ∈ U, ∃ j ∈ s, z ∈ ball j d) {t : ℝ} (p : t ∈ Ioo 0 T)
    (e : combined P (sensor.theta a.p) (sensor.gain a.p P) t 0 = 0) :
    Fast.Matches (combined P (sensor.theta a.p) (sensor.gain a.p P)) t
      (P.loss+Rel.Transfer.Sensors.shift P)
      ((onException E)ᶜ.indicator (eval (mix s g Y) t))
      ((onException E)ᶜ.indicator (timeSlope (mix s g Y) t)) := by
  intro z
  by_cases b : z ∈ E
  · refine ⟨0,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
      rw [indicator_of_notMem (by exact fun a => a b)]
      exact j
    rw [e]
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
    rw [indicator_of_notMem (by exact fun a => a b),j]
    simp

  have r₀ (y : Species.Momentum) : (z,y) ∈ (onException E)ᶜ := b
  by_cases i : ∃ j ∈ s, g j z ≠ 0
  · obtain ⟨j,m,n⟩ := i
    have a := h.one w b m n
    refine ⟨V j t,?_,?_⟩
    · filter_upwards [(r j).agrees t (Ioo_subset_Icc_self p)] with y l
      rw [indicator_of_mem (r₀ _),eval,h.single Y m n,a,one_mul]
      exact l
    filter_upwards [(r j).ode t p] with y l
    rw [indicator_of_mem (r₀ _),h.single_time r m n,a,one_mul,← l]
  push Not at i
  refine ⟨0,?_,?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
    rw [indicator_of_mem (r₀ _),eval,mix_zero i]
    exact j
  rw [e]
  filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
  rw [indicator_of_mem (r₀ _),h.zero_time r i,j]
  simp

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
