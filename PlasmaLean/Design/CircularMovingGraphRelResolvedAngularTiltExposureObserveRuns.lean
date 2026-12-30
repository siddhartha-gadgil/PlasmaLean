/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveDefect
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveReady

/-! # Pulse comparison for a general observation clock -/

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

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

section
variable {y : ℝ} {α : Fin 6 → ℝ}

theorem compare_scaled (h : Profile X) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η)
    (m : ∀ i, 0 ≤ α i) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)} {n : ℕ}
    (a : Prepared d₀ X T η γ t y d n)
    (i : Angular.size (Angular.discrepancy (d.evolution.run n).f (Mixed.witness d₀ α y X γ) 0) ≤ t*η + |y⁻¹| * η)
    (z : Angular.Bound (Mixed.corrected d₀ α y X (t+γ) - Mixed.corrected d₀ α y X t) (t*η))
    (r : 4*t*K ≤ 1) :
    Angular.Bound (y • (⇑((d.evolution.run n).f t) - Mixed.moving d₀ α t) - X (y*t))
      ((T * charge K + 2) * η) := by
  have c := pulse_compare (d.evolution.run n).full (d.evolution.pos n)
    (Mixed.witness_smooth d₀ h g m) (Mixed.witness_compact d₀ h g)
    p (by positivity : 0 ≤ (2*K+5)*η) r ⟨pt.1.le,pt.2.trans (by norm_num)⟩
    (estimate d₀ h k p m q pt g l a)
  let f := (d.evolution.run n).f
  change Angular.Bound (Angular.discrepancy f (Mixed.witness d₀ α y X γ) t) _ at c
  rw [Angular.discrepancy,Mixed.witness_eval _ g (Ioc_subset_Icc_self pt)] at c
  have j := ((c.mono (add_le_add (mul_le_mul_of_nonneg_left i (by norm_num))
    le_rfl)).add z).smul y
  rw [sub_add_sub_cancel,Mixed.corrected,← sub_sub,smul_sub,smul_inv_smul₀ q.ne',abs_of_pos q] at j
  refine j.mono ?_
  have u := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right g.le) q.le) l
  have v : 0 ≤ charge K := by unfold charge; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right u v) 2) e.le)
  unfold charge
  rw [abs_of_pos (inv_pos.mpr q)]
  field_simp
  ring

end

theorem Path.compare_all (z : Path a R y α) (T : ℝ) (k : Budget b L hi K) (p : 0 ≤ K) (e : 0 < η) :
    ∀ᶠ i₀ in atTop,
      ∀ {X}, Plan d₀ (T+1) η (y i₀) (α i₀) X → ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α i₀)),
      ∀ t ∈ Ioc (0:ℝ) (T/y i₀), ∀ᶠ n in atTop,
      Angular.Bound (y i₀ • (⇑((d.evolution.run n).f t) - Mixed.moving d₀ (α i₀) t) - X (y i₀*t))
        (((T+1) * charge K + 2) * η) := by
  obtain ⟨σ,u,f⟩ := small_time (4*K) zero_lt_one
  have l : Tendsto (fun i => T/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    z.high
  filter_upwards [z.ready d₀ (T+1) e,l.eventually (gt_mem_nhds u.1)]
    with i₀ c v X h d t b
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
    (init _ ?_) a' ((show 4*t*K = t*(4*K) by ring).trans_le (f _ ⟨b.1.le,r⟩))
  rw [phase_at_zero]
  exact d.profile.data.law

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
