/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumBand
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumConeGrowth

/-! # Every direction sees the helium current on the warm band -/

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

theorem band_sign (s : Sensor.SharpSpan v) (b : Family J x (chargeUnit ε) M 10)
    (p : 0 < ε) (w : ℝ) (pw : 0 < w) :
    ∀ᶠ Λ in atTop, ∀ {L F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
      {rate : Fin 6 → ℝ → ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField}
      (d : BalancedPulse b W S w Λ L F hi rate) (_ : Measurement d),
      ∀ E : Space, ‖E‖ = 1 → SignOn d (band v w Λ) E := by
  obtain ⟨κ,k,f⟩ := caps u s
  obtain ⟨δ,o,j⟩ := directional x κ k
  obtain ⟨r₀,i,y⟩ := warm_patch J k.1
  have t : Tendsto (fun Λ : ℝ => w/Λ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have e := t.const_mul M
  rw [mul_zero] at e
  filter_upwards [t.eventually (gt_mem_nhds i),
    e.eventually (gt_mem_nhds (lt_min o (by norm_num : (0:ℝ) < 1/20))),
    eventually_gt_atTop (0:ℝ)] with Λ l h q
  intro L F hi rate W S d r E n
  obtain ⟨U,a,⟨z,m⟩,sub,g⟩ := y _ ⟨div_pos pw q,l.le⟩ E (f E n)
  obtain ⟨dδ,thin⟩ := lt_min_iff.mp h
  have op : IsOpen (expand Λ U) := a.preimage
    (show Continuous (fun y : Space => Λ⁻¹ • y) by fun_prop)
  apply (j d r p).patch op ⟨Λ • z,(expand_mem q).mpr m⟩ (preimage_mono sub) n
  apply (ae_restrict_iff' op.measurableSet).mpr
  filter_upwards [active d r thin.le] with a h n
  obtain ⟨i,c,k,m⟩ := g (Λ⁻¹ • a) n
  have t := current_expand q (w/Λ) (sheets v) u.measurable a
  rw [mul_div_cancel₀ _ q.ne'] at t
  have l : (J.state w Λ (S (w/Λ))).pressure a ∈ Icc (28:ℝ) 30 := by
    rw [pressure_eq,pressure_scale J q]
    exact c
  refine ⟨h ?_ l (t.trans_ne (smul_ne_zero (inv_ne_zero q.ne') k)),?_,?_⟩
  · have b' := fraction_expand q (w/Λ) v.v.dom.oo.measurableSet a
    rw [mul_div_cancel₀ _ q.ne'] at b'
    exact i.trans_eq b'.symm
  · intro y
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right dδ.le ((show (0:ℝ) ≤ 28 by norm_num).trans l.1)) (sq_nonneg _))
    rw [pressure_eq,pressure_scale J q]
    exact d.stress.bound _ _
  change κ * ‖sheetCurrent w (surface Λ (sheets v)) (fun y => u.weight (Λ⁻¹ • y)) a‖ ≤
    |⟪sheetCurrent w (surface Λ (sheets v)) (fun y => u.weight (Λ⁻¹ • y)) a,E⟫|
  rw [t]
  exact cone_scale q m

end Helium

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
