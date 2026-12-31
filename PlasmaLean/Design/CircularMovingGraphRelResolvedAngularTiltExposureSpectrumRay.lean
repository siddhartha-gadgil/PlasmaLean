/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumTracking
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationRelative

/-! # Strictly increasing dipole energy and its time integral scale -/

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


def energyRay (d : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ)
    (P : MaxwellGroup.State →L[ℝ] H) (t : ℝ) :=
  energyRate ‖P (Relaxation.profile d.profile.data (α 0*t) (α 2*t))‖

def jouleRay (d : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ)
    (P : MaxwellGroup.State →L[ℝ] H) (t : ℝ) :=
  energyRay d α P t * t^2

theorem ray_cont (p : ∀ i, 0 ≤ α i) :
    ContinuousOn (energyRay d₀ α P) (Ici 0) := by
  have k (i) : ContinuousOn (fun t => average d₀.profile.data i (α i*t)) (Ici 0) :=
    (average_cont _ _).comp (continuous_const.mul continuous_id').continuousOn
      (fun _ h => mul_nonneg (p i) h)
  exact continuousOn_const.mul
    ((P.continuous.comp_continuousOn ((k 0).add (k 2))).norm.pow 2)

theorem ray_zero : energyRay d₀ α P 0 = 0 := by
  simp [energyRay,energyRate,Relaxation.profile,Relaxation.average_zero]

theorem ray_strict (m : Visible (current₀ d₀) P) (p : ∀ i, 0 ≤ α i)
    (v : 0 < intensity α) :
    StrictMonoOn (energyRay d₀ α P) (Ici 0) := by
  intro s hs t _ i
  have o : 0 ≤ s := hs
  exact energyRate_strict (norm_nonneg _) (profile_increase d₀ m (mul_nonneg (p 0) o)
    (mul_nonneg (p 2) o) (mul_le_mul_of_nonneg_left i.le (p 0))
    (mul_le_mul_of_nonneg_left i.le (p 2)) (by rw [← add_mul,← add_mul]; exact mul_lt_mul_of_pos_left i v))

theorem ray_pos (m : Visible (current₀ d₀) P) (p : ∀ i, 0 ≤ α i)
    (v : 0 < intensity α) (a : 0 < t) : 0 < energyRay d₀ α P t :=
  ray_zero.ge.trans_lt (ray_strict m p v le_rfl a.le a)

theorem joule_strict (m : Visible (current₀ d₀) P) (p : ∀ i, 0 ≤ α i)
    (v : 0 < intensity α) :
    StrictMonoOn (jouleRay d₀ α P) (Ici 0) := by
  intro s hs t ht k
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (ray_strict m p v hs ht k).le (pow_lt_pow_left₀ k hs (by norm_num : 2 ≠ 0))
    (sq_nonneg _) (ray_pos m p v (lt_of_le_of_lt hs k))

theorem joule_growth (m : Visible (current₀ d₀) P) (p : ∀ i, 0 ≤ α i)
    (v : 0 < intensity α) (k : 1 < a) (j : 0 < g) (l : g ≤ a^2) (o : 0 < t) :
    g * jouleRay d₀ α P t ≤ jouleRay d₀ α P (a*t) := by
  have u := lt_mul_of_one_lt_left o k
  rw [jouleRay,jouleRay,mul_pow,mul_left_comm]
  exact mul_le_mul (ray_strict m p v o.le (o.trans u).le u).le
    (mul_le_mul_of_nonneg_right l (sq_nonneg _))
    (by positivity) (ray_pos m p v (o.trans u)).le

end Timing

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
