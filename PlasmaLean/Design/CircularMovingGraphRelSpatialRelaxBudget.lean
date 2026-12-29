/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxPrice

/-! # A common integral estimate for all release-layer forcings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

open CollarEnergy

/-- Both coefficients in this budget precede the choice of scattering rates. -/
structure Budget (V₀ E₀ : ℝ) : Prop where
  pos : ∀ i, 0 ≤ α i
  size : 0 < Λ
  measure : MeasureTheory.volume.real (collar d.v Λ 23) ≤ V₀ * Λ^2
  energy : ∀ t ∈ Icc (0:ℝ) 10, (∫ z in collar d.v Λ 23, cost r t z) ≤ E₀ * Λ^2

theorem field_controls (t : ℝ) (z : Space) :
    1 + ‖wave r t z‖ ≤ 2 + cost r t z := by
  have k : 0 ≤ CollarEnergy.energy (r.cells t z) := by
    apply integral_nonneg_of_ae
    filter_upwards [r.traces.box t z] with y hy
    exact mul_nonneg hy.1 (Collision.H_pos (masses_pos _) _).le
  unfold CollarEnergy.cost CollarEnergy.density
  nlinarith [sq_nonneg (‖wave r t z‖-1)]

variable {r} {V₀ E₀ K : ℝ}

theorem Budget.bound (j : Budget r V₀ E₀) (ht : t ∈ Icc (0:ℝ) 10)
    {g : Space → ℝ} (k : 0 ≤ K)
    (off : ∀ z, z ∉ collar d.v Λ 23 → g z = 0)
    (h : ∀ z, ‖g z‖ ≤ K * (1 + ‖wave r t z‖)) :
    ‖∫ z, g z‖ ≤ K * (2*V₀ + E₀) * Λ^2 := by
  have u := collar_compact d.v j.size 23
  have i : IntegrableOn (fun _ => (2:ℝ)) (collar d.v Λ 23) :=
    integrableOn_const u.measure_lt_top.ne
  have l : IntegrableOn (cost r t) (collar d.v Λ 23) :=
    ((ledger r j.pos).energy t).integrableOn
  rw [support_integral u.measurableSet off]
  refine (norm_integral_le_of_norm_le ((i.add l).const_mul K) ?_).trans ?_
  · filter_upwards with z
    exact (h z).trans (mul_le_mul_of_nonneg_left (field_controls r t z) k)
  simp only [integral_const_mul,Pi.add_apply]
  rw [integral_add i l,setIntegral_const,smul_eq_mul,mul_assoc K]
  exact mul_le_mul_of_nonneg_left (by linarith only [j.measure,j.energy t ht]) k

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
