/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesScale

/-! # Componentwise scaling in the phase norm -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

theorem scale_bound {f : Species.Phase → ℝ} (v : Fin 6 → ℝ) {A : ℝ}
    (h : Angular.Bound f A) : Angular.Bound (scale v f) (‖v‖ * A) := by
  have b := h.smul ‖v‖
  have j : AEStronglyMeasurable (scale v f) Species.ν :=
    h.mem.aestronglyMeasurable.mul
      (((measurable_of_finite (f:=v)).comp measurable_snd.fst).aestronglyMeasurable)
  have c (z : Species.Phase) : ‖scale v f z‖ ≤ ‖(‖v‖ • f) z‖ := by
    rw [scale,norm_mul,Pi.smul_apply,norm_smul,norm_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v _) (norm_nonneg _)
  refine ⟨b.mem.mono j (Eventually.of_forall c), (ENNReal.toReal_mono b.mem.eLpNorm_lt_top.ne
    (eLpNorm_mono j c)).trans (b.le.trans ?_)⟩
  rw [abs_norm]

theorem scale_small {f : ℝ → Species.Phase → ℝ} {A : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) T, Angular.Bound (f t) A) {v : ℕ → Fin 6 → ℝ}
    (k : Tendsto v atTop (𝓝 0)) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) T, Angular.Bound (scale (v n) (f t)) η := by
  have l : Tendsto (fun n => ‖v n‖ * A) atTop (𝓝 0) := by simpa using k.norm.mul_const A
  filter_upwards [l.eventually (gt_mem_nhds p)] with n b s w
  exact (scale_bound _ (h s w)).mono b.le

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
