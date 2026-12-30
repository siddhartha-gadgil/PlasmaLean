/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipShift

/-! # Averaging endpoint and drift terms costs at most six directional caps -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

theorem price_start (P : Measure Kinetic.Book) (A : Set Space) (σ a : ℝ) (p : 0 < Δ) :
    switchPrice P A σ a (a+2*Δ) Δ =
      massAt P A σ a (a+2*Δ) + (1/Δ)*∫ t in Ioc (0:ℝ) (2*Δ), massAt P A σ a (a+t) := by
  have e := intervalIntegral.integral_comp_add_left (a:=0) (b:=2*Δ) (massAt P A σ a) a
  rw [add_zero,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Δ),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity : 0 ≤ 2*Δ))] at e
  rw [switchPrice,e]

theorem price_total [IsFiniteMeasure P] (h : ClockData P A i) (o : IsOpen A)
    (q : |σ| = 1) (pd : Δ ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (fun a => switchPrice P A σ a (a+2*Δ) Δ) (Ioc (1:ℝ) 2) ∧
    (∫ a in Ioc (1:ℝ) 2, switchPrice P A σ a (a+2*Δ) Δ) ≤ 6 * dirTotal P A σ Δ := by
  have p := pd.1
  have e : 0 < 2*Δ := by positivity
  have j : 2+2*Δ ≤ 10 := by linarith [pd.2]
  have u := lagged_cost h o q e (right_mem_Icc.mpr e.le) j
  have y := lagged_int P o σ (2*Δ)
  have g : (∫ t in Ioc (0:ℝ) (2*Δ), ∫ a in Ioc (1:ℝ) 2, massAt P A σ a (a+t)) ≤
      2*Δ * dirTotal P A σ (2*Δ) := by
    refine (setIntegral_mono_on y.integral_prod_right
      (integrable_const (dirTotal P A σ (2*Δ))) measurableSet_Ioc ?_).trans_eq ?_
    · intro t b
      exact (lagged_cost h o q e (Ioc_subset_Icc_self b) (by linarith [b.2])).2
    rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,sub_zero,max_eq_left e.le]
  have r : dirTotal P A σ (2*Δ) ≤ 2 * dirTotal P A σ Δ := by
    unfold dirTotal
    rw [← integral_const_mul]
    exact integral_mono (h.dirCost q e) ((h.dirCost q p).const_mul _) (dirCost_double A σ p)
  simp_rw [price_start P A σ _ p]
  have f : Integrable (fun a => 1/Δ * ∫ t in Ioc (0:ℝ) (2*Δ), massAt P A σ a (a+t))
      (volume.restrict (Ioc (1:ℝ) 2)) := y.integral_prod_left.const_mul _
  refine ⟨u.1.add f,?_⟩
  rw [integral_add u.1 f,integral_const_mul,integral_integral_swap y]
  refine (add_le_add u.2 (mul_le_mul_of_nonneg_left g (by positivity))).trans ?_
  rw [show 1/Δ * (2*Δ * dirTotal P A σ (2*Δ)) = 2 * dirTotal P A σ (2*Δ) by field_simp]
  linarith

theorem directional_payment [IsFiniteMeasure P] (h : ClockData P A i) (o : IsOpen A)
    (q : |σ| = 1) (pd : Δ ∈ Ioc (0:ℝ) 1) (K : ℝ)
    (g : ∀ a ∈ Ioc (1:ℝ) 2, K ≤ switchPrice P A σ a (a+2*Δ) Δ) :
    K/6 ≤ dirTotal P A σ Δ := by
  obtain ⟨m,t⟩ := price_total h o q pd
  have b := (setIntegral_mono_on (integrable_const K) m measurableSet_Ioc g).trans t
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul] at b
  norm_num at b
  linarith

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
