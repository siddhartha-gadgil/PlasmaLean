/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationIntensity

/-! # The two dipole terms on the complete exposure scale -/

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

open Onset.Relaxation

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
variable {R η : ℝ}

/-- Signed, normalized angular contribution at the actual deuteron and
electron exposures. Other species have no dipole at release. -/
def dipoles (α : Fin 6 → ℝ) (t : ℝ) :=
  (-2:ℝ) • (t⁻¹ • Relaxation.profile d₀.profile.data (α 0*t) (α 2*t))

theorem normalized_velocity (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) :
    normalizedChange d t = (-2:ℝ) • (t⁻¹ • Relaxation.velocity d t) := by
  simp only [normalizedChange,Relaxation.velocity,smul_smul,pow_two,mul_inv_rev]

theorem small_one (i : Fin 6) (o : 0 < R) (p : 0 < η) :
    ∃ σ > (0:ℝ), ∀ r ∈ Icc (0:ℝ) R, ∀ t ∈ Ioc (0:ℝ) σ,
      ‖(-2:ℝ) • (t⁻¹ • average d₀.profile.data i (r*t)) -
        r • scatter d₀.profile.data i‖ ≤ η := by
  obtain ⟨v,g,j⟩ := Metric.tendsto_nhdsWithin_nhds.mp (small_slope d₀.profile.data i) (η/(2*R)) (by positivity)
  refine ⟨v/(2*R),by positivity,?_⟩
  intro r w t h
  rcases w.1.eq_or_lt with k|k
  · simp [← k,Relaxation.average_zero,p.le]
  have b : r*t < v := (mul_le_mul w.2 h.2 h.1.le o.le).trans_lt <| by
    rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
    nlinarith
  have q := j (show r*t ∈ Ioi (0:ℝ) from mul_pos k h.1)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos (mul_pos k h.1)]; exact b)
  rw [dist_eq_norm] at q
  have m := mul_le_mul (show 2*r ≤ 2*R from by linarith [w.2]) q.le
    (norm_nonneg _) (by positivity)
  rw [mul_div_cancel₀ _ (by positivity : 2*R ≠ 0)] at m
  have e : (-2*r) • ((r*t)⁻¹ • average d₀.profile.data i (r*t) -
      Relaxation.slope d₀.profile.data i) =
      (-2:ℝ) • (t⁻¹ • average d₀.profile.data i (r*t)) -
      r • scatter d₀.profile.data i := by
    simp only [Relaxation.slope,smul_sub,smul_neg,← neg_smul,smul_smul]
    congr 2
    · field_simp
    ring
  rw [← e,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos k,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact m

theorem small_active (o : 0 < R) (p : 0 < η) :
    ∃ σ > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 0 ≤ R → α 2 ≤ R →
    ∀ t ∈ Ioc (0:ℝ) σ,
      ‖dipoles d₀ α t - pulseSlope d₀.profile.data α 0‖ ≤ η := by
  obtain ⟨u,i,h⟩ := small_one d₀ 0 o (half_pos p)
  obtain ⟨v,j,g⟩ := small_one d₀ 2 o (half_pos p)
  refine ⟨min u v,lt_min i j,fun α a l r t m => ?_⟩
  rw [dipoles,Relaxation.profile,smul_add,smul_add,pulseSlope_zero,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add
    (h _ ⟨a 0,l⟩ t (Ioc_subset_Ioc_right (min_le_left ..) m))
    (g _ ⟨a 2,r⟩ t (Ioc_subset_Ioc_right (min_le_right ..) m))).trans_eq (add_halves η))

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
