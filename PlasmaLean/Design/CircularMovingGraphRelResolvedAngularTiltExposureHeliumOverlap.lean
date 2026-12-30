/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPatch

/-! # A positive-volume overlap between fusion and current at release -/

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


namespace Exposure

namespace Helium

open Rel.Transfer Rel.Kernel.Local.Reaction

open Velocity LaunchStress

def Overlap (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d) : Prop :=
  ∃ U : Set Space, IsOpen U ∧ U.Nonempty ∧ ∀ᵐ z ∂volume.restrict U, Live d r z

theorem overlap (b : Family J x (chargeUnit ε) M 10) (w : ℝ) (p : 0 < w) :
    ∀ᶠ Λ in atTop, ∀ {L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {rate : Fin 6 → ℝ → ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField}
      (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d), Overlap d r := by
  obtain ⟨r₀,j,y⟩ := patch J
  have t : Tendsto (fun Λ : ℝ => w/Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have e := t.const_mul M
  rw [mul_zero] at e
  filter_upwards [t.eventually (gt_mem_nhds j),
    e.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)),eventually_gt_atTop (0:ℝ)]
    with Λ s q l
  obtain ⟨U,o,⟨z,m⟩,g⟩ := y _ ⟨div_pos p l,s.le⟩
  intro L F hi rate W S d r
  refine ⟨expand Λ U,o.preimage (show Continuous (fun y : Space => Λ⁻¹ • y) by fun_prop),
    ⟨Λ • z,(expand_mem l).mpr m⟩,?_⟩
  apply (ae_restrict_iff' (o.measurableSet.preimage
    (show Measurable (fun y : Space => Λ⁻¹ • y) by fun_prop))).mpr
  filter_upwards [active d r q.le] with a h n
  obtain ⟨i,c,k⟩ := g (Λ⁻¹ • a) n
  apply h
  · have b' := fraction_expand l (w/Λ) v.v.dom.oo.measurableSet a
    rw [mul_div_cancel₀ _ l.ne'] at b'
    exact i.trans_eq b'.symm
  · rw [pressure_eq,pressure_scale J l]
    exact c
  have h' := current_expand l (w/Λ) (sheets v) u.measurable a
  rw [mul_div_cancel₀ _ l.ne'] at h'
  exact h'.trans_ne (smul_ne_zero (inv_ne_zero l.ne') k)

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
