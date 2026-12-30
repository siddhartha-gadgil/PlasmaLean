/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserve
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedStaticFree

/-! # Static launch at a clock faster than tritium relaxation -/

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


namespace Observe

variable {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison


theorem Path.static (h : Path a R y α) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (T : ℝ) (p : 0 < η) :
    ∀ᶠ n in atTop, ∀ t > (0:ℝ), y n*t ≤ T →
      Angular.Bound (Mixed.moving d₀ (α n) t - orbit d₀ 0) η ∧
      Angular.Bound (transport d₀ (Mixed.moving d₀ (α n) t) - transport d₀ (orbit d₀ 0)) η := by
  obtain ⟨τ,u,o⟩ := static_six d₀.profile.data (magnetic_cont d₀) p
  have j : Tendsto (fun n => (1+R+R)/y n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.high
  have g : Tendsto (fun n => ((1+R+R)/y n + α n 1/y n)*T) atTop (𝓝 0) := by
    simpa only [add_zero,zero_mul] using (j.add h.negligible).mul_const T
  filter_upwards [g.eventually (gt_mem_nhds u)] with n b t l e
  rw [orbit_zero,← Mixed.moving_fuels]
  have a : 0 ≤ R := (h.pos n 0).trans (h.left n)
  have m : ∀ i, 0 ≤ Mixed.fuels (α n) i := by
    intro i
    unfold Mixed.fuels
    split
    · exact h.pos n i
    exact le_rfl
  refine o _ m t l.le ?_
  have r : Angular.six (Mixed.fuels (α n)) ≤ 1+R+R+α n 1 := by
    apply max_le
    · change 1 + α n 0 + α n 2 ≤ _
      linarith only [h.left n,h.right n,h.pos n 1]
    apply (pi_norm_le_iff_of_nonneg (by linarith only [a,h.pos n 1])).mpr
    intro i
    rw [Real.norm_of_nonneg (m i)]
    fin_cases i <;> norm_num [Mixed.fuels] <;> linarith only [a,h.pos n 1,h.left n,h.right n]
  apply (mul_le_mul_of_nonneg_right r l.le).trans
  have py := h.py n
  have v := h.pos n 1
  have f := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (1+R+R)/y n+α n 1/y n)
  rw [← add_div,← mul_assoc,div_mul_cancel₀ _ py.ne'] at f
  rw [← add_div] at b
  exact f.trans b.le

end Observe

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
