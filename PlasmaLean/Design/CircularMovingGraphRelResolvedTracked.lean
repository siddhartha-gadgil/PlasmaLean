/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFixedReadings

/-! # Simultaneous bounded representatives at launch and on the protected sets -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}

theorem tracked (d : BalancedPulse b W S w Λ L F hi rate)
    (cover : Covers b y) (g : d.evolution.Traced z) (sg : Sample.Singular L rate)
    (bd : LaunchCap.Bounds v.v v.H C₀)
    (o : Observed D (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J K)
    (ho : o.Every) :
    ∃ m : Observed D (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J
      (max K (‖readB‖ * C₀ + C₀)), m.Every ∧
      ∀ (t : ℝ) (x : Space), t = 0 ∨ x ∈ shield v W w Λ →
        m.E t x = 0 ∧ m.B t x = LaunchStress.magnetic v w Λ x := by
  let E := fun (t : ℝ) (x : Space) => if t = 0 ∨ x ∈ shield v W w Λ then 0 else o.E t x
  let B := fun (t : ℝ) (x : Space) => if t = 0 ∨ x ∈ shield v W w Λ then
    LaunchStress.magnetic v w Λ x else o.B t x
  have c : MeasurableSet {p : ℝ × Space | p.1 = 0 ∨ p.2 ∈ shield v W w Λ} :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurable_snd (shield_open.measurableSet))
  have all (t : ℝ) (ht : t ∈ Icc 0 10) :
      ∀ᵐ a, a ∈ meterSet D →
        let Y := forced (field v d.width d.length) (fun s => -d.evolution.J s) t a
        E t a = readE Y ∧ B t a = readB Y + (v.H ∘ Dilation.back Λ) a := by
    filter_upwards [ho t ht,frozen_reading d cover g sg ht] with a k h ha
    by_cases j : t = 0 ∨ a ∈ shield v W w Λ
    · simp only [E,B,ite_eq_left j,h j,RelBackground.read_electric,RelBackground.read_magnetic]
      exact ⟨trivial,rfl⟩
    simpa only [E,B,ite_eq_right j] using k ha
  refine ⟨⟨E,B,Measurable.ite c measurable_const o.measE,
    Measurable.ite c ((total_continuous v d.width d.length).measurable.comp measurable_snd) o.measB,
    o.nonneg.trans (le_max_left _ _),?_,?_⟩,all,?_⟩
  · intro t a
    by_cases j : t = 0 ∨ a ∈ shield v W w Λ
    · simp only [E,B,ite_eq_left j,norm_zero]
      exact ⟨o.nonneg.trans (le_max_left _ _),
        (total_pointwise bd d.width d.length a).trans (le_max_right _ _)⟩
    simp only [E,B,ite_eq_right j]
    exact ⟨(o.bound t a).1.trans (le_max_left _ _),(o.bound t a).2.trans (le_max_left _ _)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact all t (Ioc_subset_Icc_self ht)
  · intro t a j
    exact ⟨ite_eq_left j,ite_eq_left j⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
