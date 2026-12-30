/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumWeight

/-! # Strict sign from any open set of backward emissions -/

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
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

theorem negative_open {E : Type*} [MeasurableSpace E] [TopologicalSpace E] {μ : Measure E}
    {v : E → ℝ} (i : Integrable v μ) (h : v ≤ 0) {x : E}
    (c : ∀ S ∈ 𝓝 x, 0 < μ S) (m : ∀ᶠ y in 𝓝 x, v y < 0) :
    (∫ y, v y ∂μ) < 0 := by
  rw [← neg_pos,← integral_neg]
  change 0 < ∫ y, (-v) y ∂μ
  rw [integral_pos_iff_support_of_nonneg _ i.neg]
  · apply c
    exact m.mono fun y u => neg_ne_zero.mpr u.ne
  exact fun y => neg_nonneg.mpr (h y)

theorem angle_positive (o : Direction) (S : Set Direction) (m : S ∈ 𝓝 o) :
    0 < Kernel.isotropic S := by
  rw [Kernel.isotropic,smul_apply,smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne'
    (Measure.measure_pos_of_nonempty_interior _ ⟨o,mem_interior_iff_mem_nhds.mpr m⟩).ne'

theorem emission_cont {out : Space × Space → Direction → Space}
    (h : Continuous (Function.uncurry out)) (z : Space × Space) :
    Continuous (fun v : Direction => kinetic (out z v)) :=
  kinetic_continuous.comp (h.comp (show Continuous (fun v : Direction => (z,v))
    from continuous_const.prodMk continuous_id))

theorem beam_strict (a : accepted c (p,q) ≠ 0)
    (m : kinetic (Local.alpha (p,q) o) < 1950) : beam lowBand (p+q) (p,q) < 0 := by
  refine negative_open (lowBand_weight.angle_int _ _) (fun o => lowBand_weight.nonpositive a o)
    (angle_positive o) ?_
  have h : Continuous (fun v : Direction => kinetic (Local.alpha (p,q) v)) :=
    emission_cont (out:=Local.alpha) products_continuous.1 (p,q)
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds m)] with v hv
  change kinetic (Local.alpha (p,q) v) < 1950 at hv
  rw [probe,lowBand,indicator_of_mem (mem_Iio.mpr hv),one_mul,Average.V,real_inner_smul_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Collision.H_pos Collision.positive.2.2.1 _))
    (low a (by linarith only [hv] : kinetic (Local.alpha (p,q) v) < 2000)).2

theorem Weight.zero_of_not_aligned (w : Weight f) (a : accepted c (p,q) ≠ 0)
    (m : ¬0 < ⟪p,q⟫) (j : Space) : beam f j (p,q) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with o
  have h : 2000 ≤ kinetic (Local.alpha (p,q) o) :=
    le_of_not_gt fun h => m (low a h).1
  rw [probe,w.off _ h,zero_mul]
  rfl

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
