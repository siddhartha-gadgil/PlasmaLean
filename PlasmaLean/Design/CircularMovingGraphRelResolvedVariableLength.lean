/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableDenominator

/-! # Scaling the moving-field shell while keeping a fixed physical width -/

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

theorem shell_area (k : Collar B) (l : 0 < ℓ) (p : 0 < a₀)
    (c : IsCompact (closure k.Ω))
    (price : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H₀*u)
    (small : 6*a₀ ≤ ℓ) (D : Set Space) :
    volume.real (shell k ℓ (a₀/ℓ) ∩ D) ≤ ℓ^2 * (3*a₀*H₀) := by
  have m : volume (shell k ℓ (a₀/ℓ)) ≠ ⊤ := by
    have j := c.of_isClosed_subset (strip_closed k (3*(a₀/ℓ)))
      (show k.strip (3*(a₀/ℓ)) ⊆ closure k.Ω from fun _ x => x.1)
    rw [shell,← Dilation.scaled_region l]
    exact (j.image (show Continuous (fun x : Space => ℓ • x) by fun_prop)).measure_lt_top.ne
  refine (measureReal_mono inter_subset_left m).trans ?_
  rw [shell,Dilation.volume_scale l (k.strip_measurable _)]
  have j : 3*(a₀/ℓ) ≤ 1/2 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ l).mpr (by linarith only [small])
  exact (mul_le_mul_of_nonneg_left (price _ ⟨by positivity,j⟩)
    (pow_pos l 3).le).trans_eq (by field_simp)

theorem physical_window (k : Collar B) (i : Fin 4) (l : 0 < ℓ) (p : 0 < a₀)
    (cover : L / |Collar.coupling i| * k.A ≤ a₀)
    (small : 10*a₀ < k.δ*ℓ) : Window k i ℓ L (a₀/ℓ) := by
  refine ⟨div_pos p l,?_,?_⟩
  · rw [abs_mul,abs_of_pos l,div_mul_eq_div_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right cover l.le
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ l).mpr small

theorem gain_scale (k : Collar B) (i : Fin 4) (l : 0 < ℓ) :
    gain k ℓ i = gain k 1 i / ℓ := by
  rw [gain,gain,abs_mul,abs_of_pos l,mul_one,div_mul_eq_div_div]

theorem baseline_scale (k : Collar B) (i : Fin 4) (l : 0 < ℓ) (p : 0 < a₀) :
    baseline k ℓ i L V (a₀/ℓ) = baseline k 1 i L V a₀ / ℓ := by
  simp only [baseline,geometric,abs_mul,abs_of_pos l,mul_one,div_one]
  have j := abs_pos.mpr (coupling_ne i)
  field_simp

theorem angular_scale (k : Collar B) (i : Fin 4) (l : 0 < ℓ) (p : 0 < a₀) :
    angular k ℓ i (a₀/ℓ) = angular k 1 i a₀ := by
  rw [angular,angular,gain_scale k i l]
  field_simp

theorem variance_scale (k : Collar B) (i : Fin 4) (l : 0 < ℓ) (p : 0 < a₀) :
    variance k ℓ i (a₀/ℓ) = variance k 1 i a₀ := by
  rw [variance,variance,gain_scale k i l]
  field_simp

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
