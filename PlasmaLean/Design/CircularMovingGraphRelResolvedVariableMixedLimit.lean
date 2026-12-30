/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMixedStrengths

/-! # Uniform rate cap and fixed-length rapid limit for pressure contacts -/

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


theorem mixed_upper (pc : 0 ≤ C) (l : 0 < ℓ) (t : ℝ)
    (h : ∀ i : Fin 4, t ≤ α i.castSucc.castSucc) :
    mixedAllowance C ℓ α ≤ 4 * (C/ℓ) / Real.sqrt (max 1 t) := by
  have p : 0 < Real.sqrt (max 1 t) := Real.sqrt_pos.mpr
    (zero_lt_one.trans_le (le_max_left _ _))
  have j (i : Fin 4) : allowance C ℓ (α i.castSucc.castSucc) ≤
      C / ℓ / Real.sqrt (max 1 t) :=
    div_le_div_of_nonneg_left (div_nonneg pc l.le) p
      (Real.sqrt_le_sqrt (max_le_max le_rfl (h i)))
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => j i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring)

theorem mixed_target (pc : 0 ≤ C) (p : 0 < frac) :
    ∀ᶠ Λ : ℝ in atTop, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      mixedAllowance C (SI.light*Λ) α ≤ frac := by
  have t : Tendsto (fun Λ : ℝ => (4*C)/(SI.light*Λ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop light_pos)
  filter_upwards [t.eventually (gt_mem_nhds p),eventually_gt_atTop (0:ℝ)] with Λ a u α h
  refine (mixed_upper pc (mul_pos light_pos u) 0 (α:=α) (fun _ => h _)).trans ?_
  simpa [mul_div_assoc] using a.le

theorem mixed_vanish {α : ℕ → Fin 6 → ℝ}
    (h : ∀ i : Fin 4, Tendsto (fun n => α n i.castSucc.castSucc) atTop atTop) :
    Tendsto (fun n => mixedAllowance C ℓ (α n)) atTop (𝓝 0) := by
  have b (i : Fin 4) : Tendsto (fun n => allowance C ℓ (α n i.castSucc.castSucc))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
        (fun _ => le_max_right (1:ℝ) _) (h i)))
  simpa [mixedAllowance] using tendsto_finsetSum Finset.univ (fun i _ => b i)

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
