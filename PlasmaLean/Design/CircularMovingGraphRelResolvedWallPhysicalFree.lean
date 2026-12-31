/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSolution
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTraces

/-! # Physical kinetic evolution without a causal wall separation -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℝ} {pw : 0 < w} {pΛ : 0 < Λ} {f₀ : Total}

/-- Free whole-space evolution for the same smooth actual launch. The energy
statement is for the dynamic field, particles and cooling. The static coil
field enters the equations of motion with no assumption on propagation to it. -/
structure Free (v : Device τ β) (pw : 0 < w) (pΛ : 0 < Λ) (e T : ℝ)
    (p : 0 ≤ T) (P : Parameters) (P₀ R N Q L : ℝ)
    (s : Sensors) (rate : Fin 6 → ℝ → ℝ) (f₀ : Total) (S : ℝ) where
  positive : 0 < S
  le : S ≤ T
  meas : ∀ i, Measurable (rate i)
  ε : ℕ → ℝ
  k : ℕ → MaxwellGroup.Kernel
  pos : ∀ n, 0 < ε n
  thin : Tendsto ε atTop (𝓝 0)
  unit : ∀ n, (k n).UnitAt (ε n)
  run : ∀ n, Run v pw pΛ e T p P P₀ R N Q L s f₀ (k n) meas (ε n)
  reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ (run n).time
  Y : Fin 6 → ℕ → Average.Spacetime → Space → ℝ
  z : ℕ → ℕ
  g : Fin 6 → Average.Spacetime → Space → ℝ
  J : ℝ → MaxwellGroup.State
  sample : Pulse.Sample (fun n => (run n).time) (fun n => (run n).f) S L
    (stopBudget P T N) (fun _ => 0) s P Y z g
  law : GlobalDynamics s v.a.p P masses (charges e) rate S L (Λ*R+S) g
    f₀ (field v pw pΛ) (v.H ∘ Dilation.back Λ) J
  whole : WholePulse v.a.p P masses (charges e) rate S L (Λ*R+S) (P.A+T*N) g
    f₀ (field v pw pΛ) (v.H ∘ Dilation.back Λ) J
  energy : GlobalEnergy s v.a.p P S L g f₀ (field v pw pΛ) J
  raw : RawEnergy v.a.p P S L g f₀ (field v pw pΛ) J


/-- Limiting free evolution, including every gate in the physical source. -/
theorem Run.free (r : ∀ n, Run v pw pΛ e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) f₀ (k n) h (ε n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (pe : ∀ n, 0 < ε n) (thin : Tendsto ε atTop (𝓝 0))
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ a > 0, 0 ≤ rate i a)
    (sg : Pulse.Sample.Singular L rate) (pl : 0 < L) (fl : L ≤ F) (ps : 0 < S)
    (st : S ≤ T) (reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ (r n).time)
    : Nonempty (Free v pw pΛ e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) rate f₀ S) := by
  obtain ⟨_,bd⟩ := v.cap
  have ch := v.field_continuous.measurable.comp
    (show Measurable (Dilation.back Λ) by unfold Dilation.back; fun_prop)
  obtain ⟨Y,z,g,J,a,law,en⟩ :=
    Run.global_energy_solution (incident_mem v pΛ) ch thin bd r unit ph ct pr pe pl ps reach sg thin
  have raw := a.raw_energy law en ps.le fl
  exact ⟨⟨ps,st,h,ε,k,pe,thin,unit,r,reach,Y,z,g,J,a,law,law.whole fl,en,raw⟩⟩

namespace Free

variable (r : Free v pw pΛ e T p P P₀ R N Q L s rate f₀ T)

/-- Time-slice representatives can be chosen at every physical instant. -/
abbrev Traced (u : ℝ → Space → Cell) :=
  Every.Traces v.a.p P masses (charges e) rate T L (Λ*R+T) (P.A+T*N)
    r.g f₀ (field v pw pΛ) (v.H ∘ Dilation.back Λ) r.J u

theorem every (pm : 0 ≤ P.A+T*N) (sg : Sample.Singular L rate) : ∃ u, r.Traced u := by
  have h : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  exact r.whole.every r.positive pm h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) masses_pos r.meas sg

/-- An exact full energy identity restores the previously used full
record. None of the free dynamics requires this extra input. -/
def complete (h : CoilEnergy v.a.p P T L r.g f₀ (field v pw pΛ) (v.H ∘ Dilation.back Λ) r.J) :
    Solution v pw pΛ e T p P P₀ R N Q L s rate f₀ T :=
  ⟨r.positive,r.le,r.meas,r.ε,r.k,r.pos,r.thin,r.unit,r.run,r.reach,r.Y,r.z,
    r.g,r.J,r.sample,r.law,r.whole,r.energy,r.raw,h⟩

end Free

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
