/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumTwice

/-! # Signed kinetic moments on the common measured launch -/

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
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

def pairField (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :=
  Conduction.Transit.Heat.fields (field v d.width d.length) (v.H ∘ Dilation.back Λ)
    d.evolution.J t

def change (r : Measurement d) (i : Fin 6) (a h : Space → ℝ) (t : ℝ) :=
  evolution v.a.p b.P rate (chargeUnit ε) (pairField d) r.cells (trial i a h) t

theorem weak (r : Measurement dc) (pos : ∀ j, 0 ≤ α j) (i : Fin 6)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    IntegrableOn (change r i a h) (Ioc 0 10) ∧
    ∀ t ∈ Icc (0:ℝ) 10, Relaxation.moment i a h r.cells t =
      initialMoment (trial i a h) dc.profile.data.total + ∫ s in Ioc 0 t, change r i a h s := by
  have m : Continuous (v.H ∘ Dilation.back Λ) :=
    v.field_continuous.comp (by unfold Dilation.back; fun_prop)
  obtain ⟨_,q⟩ := (r.traces.box 0 0).exists
  obtain ⟨k,c⟩ := regular_two i ca ka ch kh
  obtain ⟨j,_,e⟩ := Conduction.Transit.Heat.tested dc.evolution.whole r.traces (q.1.trans q.2) m.measurable
    ((m.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) dc.evolution.meas (SheetRun.cube_rates pos rfl L).2.2 k c
  exact ⟨j,fun t ht => (Relaxation.measured_eq ht _ _ _ _).symm.trans (e t ht)⟩

/-- Angular generator for unit strength. The factor multiplying its
image in the evolution is the chosen species rate. -/
def Image (h g : Space → ℝ) : Prop :=
  ∀ p, (1:ℝ) / ‖p‖^3 * Bath.AngleTest.lap h p = g p

theorem Image.equation (f : Image h g)
    (r : Measurement dc) (ht : t ∈ Icc (0:ℝ) 10) (i : Fin 6) (a : Space → ℝ) :
    change r i a h t =
      reactions v.a.p b.P r.cells (trial i a h) t +
      ((∫ z, motion (chargeUnit ε) (pairField dc t) r.cells (trial i a h) t z) +
        α i * Relaxation.moment i a g r.cells t) := by
  unfold change Conduction.Transit.Heat.evolution Relaxation.moment
  rw [← integral_const_mul]
  congr 2
  apply integral_congr_ae
  filter_upwards with z
  unfold Conduction.Transit.Heat.diffusion
  rw [cellLap,Finset.sum_eq_single i]
  · unfold Relaxation.sample
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    have e : (fun u => trial i a h i (t,z,u)) = fun u => a z * h u :=
      funext fun u => (trial_near ht i a h z u).eq_of_nhds
    change r.cells t z (i,p) * (α i/‖p‖^3 * Bath.AngleTest.lap
      (fun u => trial i a h i (t,z,u)) p) = _
    rw [e,lap_const,← f p]
    ring
  · intro j _ ne
    simp [cellTest,Relaxation.trial,ne,Bath.AngleTest.lap,Bath.AngleTest.curve,Function.comp_def]
  simp

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
