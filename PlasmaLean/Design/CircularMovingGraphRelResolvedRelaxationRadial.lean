/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBoundaryLayerCurrent

/-! # Individual time-dependent deficits of the dipole currents -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

def radial (Z : Zone a c 1) (q : ℝ) (Y : Data) (i : Fin 6)
    (f : ℝ → ℝ) (z : Species.Phase) :=
  (unitRate i z.2.1 * f ‖z.2.2‖) * piece Z q Y .dipole z.2.1 z.1 z.2.2

def lost (s r : ℝ) := 1 - Real.exp (-(2/r^3)*s)

theorem lost_bound (h : 0 ≤ s) {r : ℝ} (p : 0 ≤ r) :
    |lost s r| ≤ 1 := by
  have k := Real.exp_le_one_iff.mpr (show -(2/r^3)*s ≤ 0 from
    mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) h)
  rw [lost,abs_of_nonneg (sub_nonneg.mpr k)]
  exact sub_le_self _ (Real.exp_pos _).le

theorem lost_meas (s : ℝ) : Measurable (lost s) := by
  unfold lost
  fun_prop

theorem dominates {f : ℝ → ℝ} (p : ∀ r : ℝ, 0 ≤ r → |f r| ≤ 1)
    (z : Species.Phase) : |radial Z q Y i f z| ≤ envelope Z q Y z := by
  have j : |unitRate i z.2.1| ≤ 1 := by unfold unitRate; split <;> simp
  rw [radial,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) j).trans (p _ (norm_nonneg _)))).trans ?_
  exact Finset.single_le_sum (f:=fun k => |piece Z q Y k z.2.1 z.1 z.2.2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ Mode.dipole)

include l

theorem radial_mem (i : Fin 6) {f : ℝ → ℝ} (m : Measurable f)
    (p : ∀ r : ℝ, 0 ≤ r → |f r| ≤ 1) :
    MemLp (radial Z q Y i f) 2 Species.ν := by
  have h : Measurable (radial Z q Y i f) := by
    apply phase_measurable
    intro j
    have c : Measurable (fun _ : Space × Space => unitRate i j) := measurable_const
    exact (c.mul (m.comp measurable_snd.norm)).mul
      (piece_smooth l .dipole j).continuous.measurable
  refine (envelope_memLp l 2).mono h.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg ..)]
  exact dominates p z

theorem full_mem (i : Fin 6) :
    MemLp (radial Z q Y i (fun _ => 1)) 2 Species.ν :=
  radial_mem l i measurable_const (fun _ _ => by simp)

theorem lost_mem (i : Fin 6) (p : 0 ≤ t) :
    MemLp (radial Z q Y i (lost t)) 2 Species.ν :=
  radial_mem l i (lost_meas _) (fun _ h => lost_bound p h)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
