/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeDecay
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeLipschitz

/-! # Uncorrected density error with a full exponential transient -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Charged

def wave (η t : ℝ) := η + Real.exp (-(2*(η^2)⁻¹)*t)

theorem wave_nonneg (p : 0 ≤ η) (s : ℝ) : 0 ≤ wave η s :=
  add_nonneg p (Real.exp_pos _).le

theorem charged_decay (d : Loaded b W S w Λ)
    (n : ∀ i, 0 ≤ α i) (a : ∀ i, i ≠ 5 → b.Rₘ^3/η^2 ≤ α i) {t : ℝ} (e : 0 ≤ t) :
    Bound ((Mild.marked slots).indicator
      (spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t -
        radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ)))))
      (Real.exp (-(2*(η^2)⁻¹)*t) *
        size (envelope x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))) := by
  have l (i) (j : i ≠ 5) : (η^2)⁻¹ * b.Rₘ^3 ≤ α i := by
    rw [mul_comm,← div_eq_mul_inv]; exact a i j
  apply (bound (Diffusive.spin_decay d.profile.data
    (substituted (fun i _ => n i)) e (by positivity : 0 ≤ (η^2)⁻¹) (substituted l))).congr
  filter_upwards with z
  by_cases v : z ∈ Mild.marked slots
  · rw [indicator_of_mem v,indicator_of_mem v,Pi.sub_apply,Pi.sub_apply]
    have j : z.2.1 ≠ 5 := v
    unfold spin Angular.angular limitTrace Angular.evolve
    simp [replace,j]
  rw [indicator_of_notMem v,indicator_of_notMem v]

theorem Controlled.envelope (c : Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ B > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ X U : Total,
        (∀ᵐ z, atPoint X z = r.cells t z) ∧ ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
        Population b L X ∧ Population b L U ∧ Along X U (B * wave η t) := by
  obtain ⟨H,p,B,k,g⟩ := c.composite_rate h y
  let E := size (Angular.envelope x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))))
  have ep : 0 ≤ E := size_nonneg _
  refine ⟨max H (b.Rₘ^3),lt_max_of_lt_left p,max B E,lt_max_of_lt_left k,?_⟩
  intro η v α n l K r t ht
  obtain ⟨X,i,rX⟩ := population_actual r n ht
  obtain ⟨U,j,rU⟩ := population_radial h y ht
  obtain ⟨F,q,a⟩ := g η v α n (fun i j =>
    (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg η)).trans (l i j)) r t ht
  have w := charged_decay d n (fun i k =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg η)).trans (l i k)) ht.1
  rw [cut_sub] at q
  have v₀ := q.add w
  rw [sub_add_cancel] at v₀
  refine ⟨X,U,i,j,rX,rU,Along.actual (v₀.mono ?_) a i j⟩
  rw [wave,mul_comm (max B E),add_mul]
  exact add_le_add (mul_le_mul (min_le_right ..) (le_max_left ..) k.le v.1.le)
    (mul_le_mul_of_nonneg_left (le_max_right ..) (Real.exp_pos _).le)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
