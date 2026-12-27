/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnJointFamily

/-! # The homogeneous comparison on the same coils as the weak ideal evolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Set Fields MeasureTheory Axis PhaseData Forms Contract Burn.Operating
open CoilControl CoilControl.SmoothBoundary

/-- Physical surface jumps and a performance comparison using the two measured
volumes. External plant safety is a premise of the last clause. -/
def MeasuredPulse (μ : ℝ) (a b : Layer) : CoilRequirement :=
  fun v H =>
    v.ChargedJumps H μ a b ∧
    (∀ t ∈ Burn.Operating.I, v.pressure (a.pascal (10^20) t) (b.pascal (9*10^19) t) =
      v.pressure 480652.9902 432587.69118) ∧
    ∃ g : Geometry, g.Matches (core v.R v.z) (core v.S v.w) ∧
      (∫ x, v.pressure 480652.9902 432587.69118 x) = 30 * Fusion.keV * g.count 1 ∧
      ∀ plant : Plant, plant.Safe →
        FinitePulsePerformance (spec g) (history g plant a b)

/-- Match any trace satisfying the SI pressure equations to the same layer pair. -/
theorem AtPressure.measured {μ : ℝ} {a b : Layer}
    (perf : ∀ (g : Geometry) (plant : Plant), plant.Safe →
      FinitePulsePerformance (spec g) (history g plant a b))
    {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E) (H : Space → Space)
    (h : AtPressure μ 480652.9902 432587.69118 v H) :
    MeasuredPulse μ a b v H := by
  obtain ⟨pl,ctr,⟨Ω,vac,away,eq⟩,ji,jo⟩ := h
  have proper : core v.S v.w ≠ univ := by
    intro he
    have mem : Forms.torusMap v.S v.w 0 ∈ core v.S v.w := he.symm ▸ mem_univ _
    exact pathComponentIn_subset mem (mem_range_self _)
  obtain ⟨g,hg⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested ⟨_,ctr⟩ proper
  exact ⟨v.charged_jumps pl vac away eq ji jo a b,fun t _ => v.burn_pressure a b t,
    g,hg,v.pressure_integral hg,perf g⟩

/-- Further open trace conditions and an arbitrarily thin reference
annulus are compatible with the same homogeneous pulse. -/
theorem coil_joint_select (μ τ : ℝ) (hp : 0 < μ) (pt : 0 < τ)
    {C : CurvedFace → CurvedFace → ℝ → Prop} (hc : ByNarrowing C)
    {req : CoilRequirement} (hd : ByTracing μ 480652.9902 432587.69118 C req) :
    ∃ a b : Layer, Nominal 0.01 a ∧ Nominal 0.009 b ∧
      (∀ i, a.temp i 0 = 15 ∧ b.temp i 0 = 15) ∧
      WeakCoilFamily μ 480652.9902 432587.69118 τ (fun v H =>
        req v H ∧ AtPressure μ 480652.9902 432587.69118 v H ∧ MeasuredPulse μ a b v H) := by
  obtain ⟨a,b,ha,hb,perf⟩ := homogeneous_performance
  refine ⟨a,b,ha,hb,fun i => ⟨ha.launch i,hb.launch i⟩,
    coil_weak_select μ _ _ τ hp (by norm_num) (by norm_num) pt hc
      (hd.and_pressure (extra := fun v H =>
        AtPressure μ 480652.9902 432587.69118 v H ∧ MeasuredPulse μ a b v H) ?_)⟩
  intro K l j A B D E v H h
  exact ⟨h,AtPressure.measured perf v H h⟩

/-- A single family with all conclusions of the weak ideal evolution theorem,
the pressure equations, and the nominal ten-second homogeneous comparison.
No estimate on a spatially evolving kinetic pressure is asserted. -/
theorem coil_joint_performance (μ τ : ℝ) (hp : 0 < μ) (pt : 0 < τ) :
    ∃ a b : Layer, Nominal 0.01 a ∧ Nominal 0.009 b ∧
      (∀ i, a.temp i 0 = 15 ∧ b.temp i 0 = 15) ∧
      WeakCoilFamily μ 480652.9902 432587.69118 τ (fun v H =>
        AtPressure μ 480652.9902 432587.69118 v H ∧ MeasuredPulse μ a b v H) := by
  obtain ⟨a,b,ha,hb,perf⟩ := homogeneous_performance
  refine ⟨a,b,ha,hb,fun i => ⟨ha.launch i,hb.launch i⟩,
    coil_weak_extend μ _ _ τ hp (by norm_num) (by norm_num) pt _ ?_⟩
  intro K l j A B D E v H h
  exact ⟨h,AtPressure.measured perf v H h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
