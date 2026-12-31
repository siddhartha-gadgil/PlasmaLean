/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumScaleError

/-! # Prediction of all absolute energy crossing times -/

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

namespace Timing
open Onset.Relaxation Sensor
variable {α : Fin 6 → ℝ} {Y : ℝ → ℝ} {a c C r R σ η U E : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H} {G : ℝ}
  {d₀ : BalancedPulse b W S w Λ L F hi rate}
variable {j g : ℝ} {m : ℝ → ℝ}


theorem ray_floor (h : Visible (current₀ d₀) P) (k : 0 < j) (y : Sees d₀ P j)
    (p : ∀ i, 0 ≤ α i) (x : 0 < t) (m : U ≤ 1) (v : U ≤ intensity α * t) (q : 0 ≤ U) :
    energyRate (j/2 * U) ≤ energyRay d₀ α P t := by
  have n := profile_lower d₀ h k y (mul_nonneg (p 0) x.le) (mul_nonneg (p 2) x.le)
  rw [← add_mul] at n
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (half_pos k).le q)
    ((mul_le_mul_of_nonneg_left (le_min m v) (half_pos k).le).trans n) 2) unit_pos.le

def jouleFloor (j σ a : ℝ) := energyRate (j/2 * (σ/a)) * (σ/a)^2

theorem jouleFloor_pos (k : 0 < j) (p : 0 < σ) (l : 0 < a) :
    0 < jouleFloor j σ a :=
  mul_pos (energyRate_pos (mul_pos (half_pos k) (div_pos p l))) (pow_pos (div_pos p l) _)

theorem joule_tracked (h : Visible (current₀ d₀) P) (k : 0 < j) (y : Sees d₀ P j)
    (p : ∀ i, 0 ≤ α i) (v : 1 ≤ intensity α) (a₀ : 1 < a)
    (i : η ∈ Ioo (0:ℝ) 1) (l : 1+η ≤ g) (u : 1 < (1-η)*g) (b : g ≤ a^2)
    (o : σ ∈ Ioc (0:ℝ) 1) (m : Readout d₀ dc P Y G)
    (w : Stable (perSquare Y) (energyRay d₀ α P) σ η)
    (e : E ∈ Ioc (0:ℝ) (jouleFloor j σ a)) :
    Tracked Y (jouleRay d₀ α P) E σ a := by
  have n := zero_lt_one.trans_le v
  have r := zero_lt_one.trans a₀
  have x := div_pos o.1 r
  have z := ray_floor h k y p x ((div_le_self o.1.le a₀.le).trans o.2)
    (le_mul_of_one_le_left x.le v) x.le
  exact tracked a₀ i l u x (mul_div_cancel₀ σ r.ne').le
    ((ray_cont p).mul (continuousOn_id.pow 2)) (by simp [jouleRay])
    (joule_strict h p n)
    (fun _ a => joule_growth h p n a₀ ((add_pos zero_lt_one i.1).trans_le l) b a.1)
    ((continuous m).mono (Ioc_subset_Ioc_right (o.2.trans (by norm_num))))
    (stable_joules w) ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right z (sq_nonneg _))⟩

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
