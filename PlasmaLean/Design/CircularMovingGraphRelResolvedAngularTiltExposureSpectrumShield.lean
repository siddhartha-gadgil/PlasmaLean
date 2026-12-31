/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumTransport

/-! # On the cold rim nontritium terms freeze before angular averaging -/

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
namespace Spectrum

open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}
variable {e : Space} {η : ℝ}


def Fixed (a : Spectrum) : Prop :=
  ∀ i, i = 0 ∨ i = 2 → i ∉ a.lost ∧ a.k i = 0

theorem base_fixed : base.Fixed := by simp [Fixed,base,finite]

theorem Path.fixed {a : Spectrum} {R : ℝ} {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}
    (h : a.Path R y α) : a.Fixed := by
  intro i k
  have r : ∀ n, α n i ≤ R := by rcases k with rfl|rfl; exact h.left; exact h.right
  have j : Tendsto (fun n => α n i/y n) atTop (𝓝 0) := by
    have p := h.high.inv_tendsto_atTop.const_mul R
    rw [mul_zero] at p
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds p
      (fun n => div_nonneg (h.pos _ _) (h.py _).le) (fun n => ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (r _) (inv_nonneg.mpr (h.py _).le)
  have v : i ∉ a.lost := by
    intro b
    obtain ⟨n,u,w⟩ := ((h.diverge i b).eventually (eventually_gt_atTop 1) |>.and
      (j.eventually (gt_mem_nhds zero_lt_one))).exists
    exact u.not_ge w.le
  exact ⟨v,tendsto_nhds_unique (h.finite _ v) j⟩

variable (a : Spectrum) (d₀ : BalancedPulse b W S w Λ L F hi rate)

def instant (s t : ℝ) :=
  a.kernel (chargeUnit ε) L t (a.driver d₀ s)

def steady (s t : ℝ) :=
  (a.mask t).transform (a.driver d₀ s) + pack (Tritium.screen 1 (a.drift d₀ s t))

theorem current_steady (h : 0 ≤ s) (t : ℝ) :
    current (chargeUnit ε) L (a.steady d₀ s t) = a.instant d₀ s t + a.spatial d₀ s t := by
  rw [steady,map_add,current_pack _ _ (Tritium.screen_mem _ (a.drift_mem d₀ h t))]
  rfl

theorem steady_ae (h : 0 ≤ s) (t : ℝ) (g : Off d₀ δ) :
    ∀ᵐ z, gasFraction v w Λ z ≤ δ → ∀ᵐ y ∂Species.μ,
      a.steady d₀ s t (z,y) = if y.1 = 1 then 0 else -(a.drift d₀ s t (z,y)) := by
  filter_upwards [g _ (a.uniform_seed d₀ h),
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add ((a.mask t).transform (a.driver d₀ s))
      (pack (Tritium.screen 1 (a.drift d₀ s t)))),
    Measure.ae_ae_of_ae_prod ((a.mask t).ae (a.driver d₀ s)),
    Measure.ae_ae_of_ae_prod (pack_ae (Tritium.screen_mem _ (a.drift_mem d₀ h t))),
    Measure.ae_ae_of_ae_prod (a.driver_ae d₀ h)] with z i l m n q u
  filter_upwards [i u,l,m,n,q] with y c v f r w
  rw [steady,v,Pi.add_apply,r,f,w,drive,Pi.sub_apply,c]
  by_cases e : y.1 = 1 <;> simp [Tritium.screen,e,drift,transport]

theorem drift_eq (f : a.Fixed) (h : 0 ≤ s) (t : ℝ) (z : Space)
    (y : Species.Momentum) (m : y.1 ≠ 1) :
    a.drift d₀ s t (z,y) = base.drift d₀ 0 0 (z,y) := by
  rw [drift,drift,transport,transport]
  by_cases k : 3 ≤ y.1
  · rw [Rates.product_drift (a.uniform_seed d₀ h) (z,y) k,
      Rates.product_drift (base.uniform_seed d₀ le_rfl) (z,y) k,mul_zero,mul_zero]
  have u : y.1 = 0 ∨ y.1 = 2 := by omega
  rw [(a.uniform_seed d₀ h).drift (z,y) m,(base.uniform_seed d₀ le_rfl).drift (z,y) m]
  simp [multiplier,(f _ u).1,(f _ u).2,base,finite]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
