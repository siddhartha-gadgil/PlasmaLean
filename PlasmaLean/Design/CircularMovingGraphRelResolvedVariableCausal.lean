/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableInterfaces

/-! # An incoming particle must lie within light travel distance of every later contact -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Interface
variable {O : Set Space}


/-- Full ten-second light-travel tube in laboratory coordinates. -/
def cone (U : Set Space) (ℓ : ℝ) : Set Space :=
  Dilation.back ℓ ⁻¹' cthickening (SI.light*10/ℓ) U

theorem cone_meas (U : Set Space) (ℓ : ℝ) : MeasurableSet (cone U ℓ) :=
  isClosed_cthickening.measurableSet.preimage
    (show Continuous (Dilation.back ℓ) by unfold Dilation.back; fun_prop).measurable

/-- This estimate uses only causality and the endpoints, so it includes
positive source histories even when the momentum diffuses. -/
theorem causal_contact {s : SI.System W} (g : Gross.Tree.Kinetic.Process D s i R)
    (l : 0 < ℓ) (U : Set Space) :
    R.real (reaching U ℓ) ≤ R.real (arriving (cone U ℓ)) := by
  have := g.finite
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [g.histories] with z h
  rintro ⟨t,q,e⟩
  obtain ⟨_,a,_,_,_,b,j,_⟩ := h
  have f : travel z 0 = z first := instant_first ▸ a first
  have n : travel z 10 = z last := instant_last ▸ a last
  have o : (0:ℝ) ∈ I := ⟨le_rfl,by norm_num⟩
  have p : (10:ℝ) ∈ I := ⟨by norm_num,le_rfl⟩
  have y : (z first).1 ∈ I := by rw [← f]; exact (b _ o).1
  have x : (z last).1 ∈ I := by rw [← n]; exact (b _ p).1
  have r : t ∈ I := Icc_subset_Icc y.1 x.2 q
  have k : ‖(travel z t).2.1 - (travel z 0).2.1‖ ≤
      SI.light*((travel z t).1-(travel z 0).1) := (j 0 o t r r.1).1.2
  rw [f] at k
  have m := k.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ y.1).trans (b _ r).1.2) light_pos.le)
  refine mem_cthickening_of_dist_le _ _ _ U e ?_
  change dist (ℓ⁻¹ • (z first).2.1) (ℓ⁻¹ • (travel z t).2.1) ≤ _
  rw [dist_comm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr l).le,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left m (inv_pos.mpr l).le
end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
