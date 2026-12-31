/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumFloor

/-! # Energy predictions on every detector containing a cold rim -/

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {Y : ℝ → ℝ} {G η : ℝ}
variable {β₀ : Fin 6 → ℝ}
    {d₀ : BalancedPulse b W S w Λ L F hi (fun i z => β₀ i/z^3)}

def prediction (d : BalancedPulse b W S w Λ L F hi rate)
    (α : Fin 6 → ℝ) (P : MaxwellGroup.State →L[ℝ] H) (t : ℝ) :=
  pressureUnit * SI.light^3 * ‖P (model d α t)‖^2 / 8

theorem bounds (r₀ : Measurement d₀) (p₀ : ∀ i, 0 ≤ β₀ i) (h : Polarized d₀ m C)
    (o : 0 < δ) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ t ∈ Ioc (0:ℝ) σ,
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {P : MaxwellGroup.State →L[ℝ] H}, ‖P‖ ≤ 1 → ReadsBand P (rim v w Λ δ) →
      prediction d₀ α P t ∈ Icc (r * scale α t ^ 2) (B * scale α t ^ 2) := by
  obtain ⟨r,j,σ,l,k⟩ := model_floor r₀ p₀ h o
  obtain ⟨B,u,y⟩ := model_bound d₀
  have v₀ : 0 < pressureUnit * SI.light^3 := by linarith only [unit_pos]
  let a := pressureUnit * SI.light^3 / 8
  have p : 0 < a := div_pos v₀ (by norm_num)
  refine ⟨a*r^2,by positivity,a*B^2,by positivity,σ,l,?_⟩
  intro α b t w H _ _ P i m
  obtain ⟨e,n,g⟩ := m
  have e₀ := (k α b t w e n).trans (g _)
  have e₁ := (contraction i _).trans (y α b t w.1)
  rw [prediction,← div_mul_eq_mul_div]
  change a * ‖P (model d₀ α t)‖^2 ∈ _
  simp only [mem_Icc,mul_assoc,← mul_pow]
  have z := scale_pos α t
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg j.le z.le) e₀ 2) p.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e₁ 2) p.le⟩

theorem record_bounds {V E c r B q s : ℝ}
    (j : 0 ≤ r) (k : 0 ≤ B) (a : q ∈ Ioc (0:ℝ) (1/2)) (g : q ≤ c) (n : 0 ≤ s)
    (m : E ∈ Icc (r*s) (B*s)) (u : |V-E| ≤ q*r*s) :
    V ∈ Icc (r/2*s) (2*B*s) ∧ |V-E| ≤ c*E := by
  have x := mul_nonneg j n
  have y := mul_nonneg k n
  have f : |V-E| ≤ (1/2)*E := by
    rw [mul_assoc] at u
    exact u.trans (mul_le_mul a.2 m.1 x (by norm_num))
  refine ⟨?_,?_⟩
  · rw [mem_Icc]
    obtain ⟨i,j⟩ := abs_le.mp f
    constructor <;> linarith only [i,j,m.1,m.2,y]
  · rw [mul_assoc] at u
    exact u.trans (mul_le_mul g m.1 x (a.1.le.trans g))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
