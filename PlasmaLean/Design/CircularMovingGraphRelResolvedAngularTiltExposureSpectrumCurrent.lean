/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumRuns
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCover
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCorrect

/-! # Strong convergence of the scaled regular current for compactified rates -/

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

variable (a : Spectrum)
    {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem consistent_bound (m : ∀ t ∈ Icc (0:ℝ) (T+1),
    Angular.Bound (⇑(a.driver d₀ t) - X t) η) (h : Profile X)
    (u : s ∈ Icc (0:ℝ) T) : ‖a.driver d₀ s - pack (X s)‖ ≤ η := by
  have j := m s ⟨u.1,u.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have a := j.congr (EventuallyEq.rfl.sub (pack_ae (h.test s).mem).symm)
  rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub ..)]
  exact a.le

theorem approximation_gap (m : ∀ t ∈ Icc (0:ℝ) (T+1),
    Angular.Bound (⇑(a.driver d₀ t) - X t) η) (h : Profile X)
    (p : 0 < η) (u : s ∈ Icc (0:ℝ) T) :
    ‖a.slope d₀ s - a.applyTo (chargeUnit ε) L (fun t => pack (X t)) s‖ ≤
      T*‖current (chargeUnit ε) L‖ * η := by
  let q := chargeUnit ε
  let C := ‖current q L‖
  have i := a.integrable q (L:=L)
    ((driver_cont d₀ a).mono (show Icc (0:ℝ) s ⊆ Ici 0 from fun _ k => k.1))
  have j := a.integrable q (L:=L) (s:=s) (P:=fun t => pack (X t)) h.strong.continuousOn
  rw [slope,applyTo,applyTo,← integral_sub i j]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C*η) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t w
    have r := a.consistent_bound d₀ m h (show t ∈ Icc (0:ℝ) T from ⟨w.1.le,w.2.trans u.2⟩)
    rw [← map_sub]
    exact (a.kernel_contract q L _ _).trans (mul_le_mul_of_nonneg_left r (norm_nonneg _))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le u.1,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.2 (norm_nonneg _)) p.le

variable {a} {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

theorem Path.current_limit (h : a.Path R y α) (d₀ : BalancedPulse b W S w Λ L F hi rate)
    (u : 0 < T) :
    ∀ η > (0:ℝ), ∀ᶠ n in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock (α n)), Measurement d →
        ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (T/y n)),
          ‖y n • (d.evolution.J t - current₀ d) -
            (y n*t) • pulseSlope d₀.profile.data (α n) t - a.slope d₀ (y n*t)‖ ≤ η := by
  intro η p
  obtain ⟨K,j,k⟩ := budget_exists b L hi
  let A := trialCost (chargeUnit ε) L T K
  let B := T*‖current (chargeUnit ε) L‖
  have l : 0 ≤ A := trialCost_nonneg _ _ j u.le
  have m : 0 ≤ B := mul_nonneg u.le (norm_nonneg _)
  let δ := η/(A+B+1)
  have v : 0 < δ := by unfold δ; positivity
  obtain ⟨X,Y,w,f,o⟩ := a.uniform (isCompact_Icc (a:=(0:ℝ)) (b:=T+1))
    ((driver_cont d₀ a).mono (fun _ s => s.1)) v
  filter_upwards [h.plan d₀ (a.driver d₀) w (by positivity : 0 ≤ T+1) o v,
    h.current_scaled d₀ k j v u,
    h.near w (chargeUnit ε) L T v,h.high.eventually (eventually_gt_atTop 0)]
    with n c g j₀ e d r

  filter_upwards [g c d r,ae_restrict_mem measurableSet_Ioc] with t q b
  have i : y n*t ∈ Icc (0:ℝ) T := ⟨mul_nonneg e.le b.1.le,
    (mul_comm ..).trans_le ((le_div_iff₀ e).mp b.2)⟩
  have z := a.approximation_gap d₀ o f v i
  rw [w.correct f (chargeUnit ε) L i.1,norm_sub_rev] at z
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add q
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (j₀ _ i) z))).trans ?_)
  change A*δ + (δ + B*δ) ≤ η
  exact le_of_eq ((show A*δ + (δ + B*δ) = (A+B+1)*δ by ring).trans
    (mul_div_cancel₀ _ (by positivity : A+B+1 ≠ 0)))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
