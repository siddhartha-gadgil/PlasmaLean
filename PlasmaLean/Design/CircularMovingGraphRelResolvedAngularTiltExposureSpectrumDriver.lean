/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDecay

/-! # Concentration of the fast tritium source at release -/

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

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}


def driver (a : Spectrum) (d₀ : BalancedPulse b W S w Λ L F hi rate) (s : ℝ) :=
  if 1 ∈ a.lost then finalSource d₀ else source d₀ (a.k 1*s)

theorem driver_cont (a : Spectrum) : ContinuousOn (a.driver d₀) (Ici 0) := by
  unfold driver
  split
  · exact continuousOn_const
  exact (source_cont d₀).comp (continuous_const.mul continuous_id).continuousOn
    fun _ h => mul_nonneg (a.pos 1) h

theorem driver_bounded :
    ∃ B > (0:ℝ), ∀ a : Spectrum, ∀ s ≥ (0:ℝ), ‖a.driver d₀ s‖ ≤ B := by
  obtain ⟨K,p,q⟩ := source_decay d₀
  refine ⟨K+‖finalSource d₀‖+1,by positivity,?_⟩
  intro a s u
  have g := mul_nonneg (a.pos 1) u
  have j : Real.exp (-gap L*(a.k 1*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gap_pos _).le) g)
  unfold driver
  split
  · linarith
  linarith only [norm_sub_norm_le (source d₀ (a.k 1*s)) (finalSource d₀),
    q _ g,mul_le_of_le_one_right p j]

theorem Path.driver_close (h : a.Path R y α) (o : 0 < η) (p : 0 < T) {σ : ℝ} (q : 0 < σ) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc σ T,
      dist (source d₀ (α n 1/y n*s)) (a.driver d₀ s) ≤ η := by
  by_cases l : (1 : Fin 6) ∈ a.lost
  · obtain ⟨K,i,z⟩ := source_decay d₀
    have b := (h.diverge 1 l).atTop_mul_const q
    have v : Tendsto (fun n => K * Real.exp (-gap L*(α n 1/y n*σ))) atTop (𝓝 0) := by
      have v := Real.tendsto_exp_atBot.comp
        (b.const_mul_atTop_of_neg (neg_neg_of_pos (gap_pos L)))
      simpa only [mul_zero,Function.comp_def] using v.const_mul K
    filter_upwards [v.eventually (gt_mem_nhds o)] with n j s m
    have w := div_nonneg (h.pos n 1) (h.py n).le
    rw [driver,ite_eq_left l,dist_eq_norm]
    refine (z _ (mul_nonneg w (q.le.trans m.1))).trans (le_trans ?_ j.le)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left m.1 w) (neg_nonpos.mpr (gap_pos L).le))) i
  have i := h.finite 1 l
  obtain ⟨r,j,z⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((source_cont d₀).mono (show Icc (0:ℝ) ((a.k 1+1)*T) ⊆ Ici 0 from Icc_subset_Ici_self))) η o
  filter_upwards [i.eventually (gt_mem_nhds (lt_add_one _)),
    (Metric.tendsto_nhds.mp i) (r/T) (div_pos j p)] with n u v s m
  rw [driver,ite_eq_right l]
  have k := div_nonneg (h.pos n 1) (h.py n).le
  have w := q.le.trans m.1
  apply le_of_lt
  refine z _ ⟨mul_nonneg k w,mul_le_mul u.le m.2 w (k.trans u.le)⟩ _
    ⟨mul_nonneg (a.pos 1) w,
      mul_le_mul (le_add_of_nonneg_right zero_le_one) m.2 w (by have := a.pos 1; positivity)⟩ ?_
  rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg w]
  rw [Real.dist_eq] at v
  exact (mul_le_mul_of_nonneg_left m.2 (abs_nonneg _)).trans_lt ((lt_div_iff₀ p).mp v)

def SourceLayer (G : ℝ → PhaseHilbert) (T η y : ℝ) (α : Fin 6 → ℝ) : Prop :=
  ∃ A ≥ (0:ℝ), ∃ σ ≥ (0:ℝ), σ*A ≤ η ∧
    (∀ t ≥ (0:ℝ), dist (source d₀ (α 1*t)) (G (y*t)) ≤ η+A) ∧
    ∀ t ≥ (0:ℝ), y*t ∈ Icc σ T → dist (source d₀ (α 1*t)) (G (y*t)) ≤ η

theorem Path.layer (h : a.Path R y α) (o : 0 < η) (p : 0 < T) :
    ∀ᶠ n in atTop, SourceLayer d₀ (a.driver d₀) T η (y n) (α n) := by
  obtain ⟨B,u,b⟩ := driver_bounded d₀
  have q : 0 < η/(2*B) := by positivity
  filter_upwards [h.driver_close d₀ o p q] with n f
  refine ⟨2*B,by positivity,η/(2*B),q.le,
    (div_mul_cancel₀ _ (by positivity : 2*B ≠ 0)).le,?_,?_⟩
  · intro t i
    have g := b (Spectrum.finite (α n)) t i
    have z : (1 : Fin 6) ∉ (Spectrum.finite (α n)).lost := by simp [Spectrum.finite]
    rw [driver,ite_eq_right z] at g
    simp only [Spectrum.finite,max_eq_right (h.pos n 1)] at g
    have y₀ := b a _ (mul_nonneg (h.py n).le i)
    rw [dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith only [g,y₀,o])
  intro t _ l
  have v := f (y n*t) l
  rwa [← mul_assoc,div_mul_cancel₀ _ (h.py n).ne'] at v

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
