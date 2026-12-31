/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumCompact

/-! # Saturated dipoles dominate the bounded tritium and product contributions -/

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

open Onset.Relaxation Sensor
variable {m : ℝ → ℝ} {C : ℝ}
variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : MaxwellGroup.State →L[ℝ] H} {r : ℝ}

theorem norm_dipoles (h : Visible (current₀ d₀) P) (p : 0 < r) (j : Sees d₀ P r)
    (a : ∀ i, 0 ≤ α i) (u : 0 < t) :
    r * min (α 0 + α 2) t⁻¹ ≤ ‖P (dipoles d₀ α t)‖ := by
  have i := profile_lower d₀ h p j (mul_nonneg (a 0) u.le) (mul_nonneg (a 2) u.le)
  rw [← add_mul,min_comm,← inv_mul_cancel₀ u.ne',← min_mul_of_nonneg _ _ u.le] at i
  rw [dipoles,map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2),Real.norm_of_nonneg (inv_nonneg.mpr u.le)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left i (inv_nonneg.mpr u.le)) (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith

theorem large_floor (h : Polarized d₀ m C) (o : 0 < δ) :
    ∃ r > (0:ℝ), ∃ R ≥ (1:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → R ≤ α 0+α 2 →
    ∀ t ∈ Ioc (0:ℝ) R⁻¹, ∀ e : Space, ‖e‖ = 1 →
      r * scale α t ≤ ‖Sensor.probe (rim v w Λ δ) e (model d₀ α t)‖ := by
  obtain ⟨B,j₀,k⟩ := signal_bounded d₀
  obtain ⟨r,p,_,l⟩ := common_floor h o
  let R := max 1 (B/(r/2))
  have f : 1 ≤ R := le_max_left ..
  refine ⟨r/2,half_pos p,R,f,?_⟩
  intro α a u t g e n
  let D := rim v w Λ δ
  have b : R ≤ min (α 0+α 2) t⁻¹ :=
    le_min u ((le_inv_comm₀ (zero_lt_one.trans_le f) g.1).mpr g.2)
  have i := norm_dipoles d₀ (all_visible h o Subset.rfl n) p
    (l D Subset.rfl e n) a g.1
  have c : B ≤ r/2 * min (α 0 + α 2) t⁻¹ :=
    (div_le_iff₀' (half_pos p)).mp ((le_max_right ..).trans b)
  have v := (contraction (probe_cap D n) _).trans (k (atTime α t))
  have w := norm_sub_norm_le (Sensor.probe D e (dipoles d₀ α t))
    (-(Sensor.probe D e ((atTime α t).signal d₀)))
  rw [norm_neg,sub_neg_eq_add,add_comm (Sensor.probe D e (dipoles d₀ α t)),← map_add] at w
  rw [scale,max_eq_right (f.trans b),model]
  change _ ≤ ‖Sensor.probe D e _‖
  linarith only [w,v,c,i]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
