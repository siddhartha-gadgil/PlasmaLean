/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCompare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveCurrent

/-! # Transfer to measured trajectories at arbitrary integrated exposure -/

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

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
open Discrepancy.Comparison

theorem Path.compare_all (z : a.Path R y α) (T : ℝ) (pt : 0 < T) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ (a.driver d₀) (T+1) η (y i₀) (α i₀) X → ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α i₀)),
      ∀ t ∈ Ioc (0:ℝ) (T/y i₀), ∀ᶠ n in atTop,
      Angular.Bound (y i₀ • (⇑((d.evolution.run n).f t) - Mixed.moving d₀ (α i₀) t) - X (y i₀*t))
        (((T+1) * fee K + 12) * η) := by
  obtain ⟨σ,u,f⟩ := small_time (4*K) zero_lt_one
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z.high
  filter_upwards [z.layer d₀ e (by positivity : 0 < T+1),z.ready d₀ (a.driver d₀) (T+1) e,
    l.eventually (gt_mem_nhds u.1)]
    with i₀ f₀ c v X h d t b
  have q := z.py i₀
  have r := b.2.trans v.le
  have x := mul_pos b.1 e
  obtain ⟨γ,⟨i,g⟩,init,a'⟩ :=
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (inv_pos.mpr q))).and
      ((Mixed.initial d₀ h.profile (z.pos i₀) (y i₀) x h.start).and
        (Mixed.corrected_right d₀ h.profile (z.pos i₀) (y i₀) b.1.le x))).exists
  have l' : y i₀*(t+γ) ≤ T+1 := by
    rw [mul_add,mul_comm (y i₀) t]
    exact add_le_add ((le_div_iff₀ q).mp b.2)
      ((mul_le_mul_of_nonneg_left g q.le).trans_eq (mul_inv_cancel₀ q.ne'))
  have j := b.2.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) q.le)
  filter_upwards [c h d t ⟨b.1,j⟩ γ i l'] with n ready
  refine compare_scaled d₀ h.profile k p e (z.pos i₀) q ⟨b.1,r.trans u.2⟩ i l' ready
    (init _ ?_) a' ((show 4*t*K = t*(4*K) by ring).trans_le (f _ ⟨b.1.le,r⟩)) f₀
  rw [phase_at_zero]
  exact d.profile.data.law

def trialCost (q L T K : ℝ) := ((T+1) * fee K + 12) * Real.sqrt (flowCost (charges q) L)

theorem trialCost_nonneg (q L : ℝ) (p : 0 ≤ K) (a : 0 ≤ T) : 0 ≤ trialCost q L T K := by
  unfold trialCost fee
  positivity

theorem Path.phase_scaled (z₀ : a.Path R y α) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (u : 0 < T) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ (a.driver d₀) (T+1) η (y i₀) (α i₀) X → ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α i₀)),
      ∀ r : Measurement d, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y i₀)),
    Angular.Bound (y i₀ • (realized (α:=α i₀) r 0 t - Mixed.moving d₀ (α i₀) t) - X (y i₀*t))
      (((T+1) * fee K + 12) * η) := by
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z₀.high
  filter_upwards [z₀.compare_all d₀ T u k p e,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with i₀ a b X h d r
  have j : Ioc (0:ℝ) (T/y i₀) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset j (weak_representatives r)] with t ht w
  have i := j ht
  have z := all_runs d i
  erw [realized,dite_eq_left w]
  refine lower_quotient (t:=y i₀) w.choose_spec.1 ?_ (h.profile.test _).mem
    (Eventually.of_forall fun n => (z (d.evolution.z n)).1) w.choose_spec.2.2 ?_
    (d.evolution.sample.mono.tendsto_atTop.eventually (a h d t ht))
  · exact angular_memLp d₀.profile.data (cubic_measurable _) (cubic_nonneg (z₀.pos i₀))
      2 ht.1.le
  unfold fee
  positivity

theorem Path.current_scaled (z₀ : a.Path R y α) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (u : 0 < T) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ (a.driver d₀) (T+1) η (y i₀) (α i₀) X → ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α i₀)),
      Measurement d → ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y i₀)),
    ‖y i₀ • (d.evolution.J t - current₀ d) -
      (y i₀*t) • pulseSlope d₀.profile.data (α i₀) t - current (chargeUnit ε) L (pack (X (y i₀*t)))‖ ≤
      trialCost (chargeUnit ε) L T K * η := by
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z₀.high
  filter_upwards [z₀.phase_scaled d₀ k p e u,
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))] with i₀ a b X h d r
  have j : Ioc (0:ℝ) (T/y i₀) ⊆ Ioc 0 10 := Ioc_subset_Ioc_right b.le
  filter_upwards [a h d r,ae_restrict_of_ae_restrict_of_subset j (Mixed.measured d₀ (z₀.pos i₀) (y i₀) r)]
    with t w v
  have f := current_gap (chargeUnit ε) L (h.profile.test _).mem w
  rw [v] at f
  exact f.trans_eq (by unfold trialCost;ring)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
