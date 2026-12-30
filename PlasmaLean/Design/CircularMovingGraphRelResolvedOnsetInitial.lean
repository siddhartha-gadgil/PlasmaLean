/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetCarries

/-! # The initial measured particle current in the energy space -/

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
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset

theorem current_mem (d : BalancedPulse b W S w Λ L F hi rate) :
    MemLp (injection ∘ fieldCurl (Traces.physical v w Λ)) 2 volume := by
  have p : ContDiff ℝ 1 (Traces.physical v w Λ) := d.initial.field.of_le (by norm_num)
  have c := p.continuous_fderiv one_ne_zero
  have g : Continuous (fieldCurl (Traces.physical v w Λ)) := by
    unfold fieldCurl curlOp
    fun_prop
  apply (injection.continuous.comp g).memLp_of_hasCompactSupport
  apply HasCompactSupport.intro (compact_enclosure v w d.length)
  intro a h
  have z := physical_off d.width d.length u (fun j => h (faces_subset j))
  rw [Function.comp_apply,z,map_zero]

def current₀ (d : BalancedPulse b W S w Λ L F hi rate) : MaxwellGroup.State :=
  (current_mem d).toLp _

theorem carries (d : BalancedPulse b W S w Λ L F hi rate) : Carries d (current₀ d) := by
  filter_upwards [(current_mem d).coeFn_toLp,Gaps.maxwell d.width d.length d.profile.data]
    with a p q
  exact p.trans q.2.symm

theorem fixed (d : BalancedPulse b W S w Λ L F hi rate) (ht : 0 ≤ t) :
    forced (field v d.width d.length) (fun _ => -current₀ d) t = field v d.width d.length :=
  (carries d).hold ht

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
