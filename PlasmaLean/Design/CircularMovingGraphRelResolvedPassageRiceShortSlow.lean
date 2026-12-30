/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortInject

/-! # Grazing marks cost little total flux -/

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

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

def slow (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ δ : ℝ) :=
  Chart.mark X '' ((block ξ i ×ˢ angularCell) ∩ {z | j.speed i σ z ≤ δ})

theorem slow_closed (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ δ : ℝ) :
    IsClosed (slow j ξ i σ δ) :=
  ((((block_compact ξ i).prod (show IsCompact angularCell from
    isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le j.speed_cont continuous_const)).image j.mark_cont).isClosed

def mass (X : Gross.Angle → Space) (ξ : Zone k c 1) (i : Fin 4) :=
  ∫ s, faceWeight ξ X i s ∂base ξ i

theorem mass_scale (ξ : Zone k c 1) (X : Gross.Angle → Space) (i : Fin 4) (ℓ : ℝ) :
    mass (ℓ • X) ξ i = ℓ^2 * mass X ξ i := by
  rw [mass,mass,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [faceWeight,faceWeight,Gross.normal_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  ring

def small (j : Chart A X) (ξ : Zone k c 1) (i : Fin 4) (σ δ : ℝ) (z : Kinetic.Book) :=
  (times A σ z).filter (fun t => travel z t ∈ slow j ξ i σ δ)

theorem slow_budget (a : ∀ g, Continuous g → Reads j ξ i σ P g) (e : 0 < δ) :
    Integrable (fun z => ((small j ξ i σ δ z).card : ℝ)) P ∧
      (∫ z, ((small j ξ i σ δ z).card : ℝ) ∂P) ≤ δ * mass X ξ i := by
  let E := slow j ξ i σ δ
  let g := E.indicator (fun _ => (1:ℝ))
  have b : Reads j ξ i σ P g := Reads.closed a (slow_closed j ξ i σ δ)
  have h : (fun z => ((small j ξ i σ δ z).card : ℝ)) = sum A σ g := by
    funext z
    rw [sum,small]
    change _ = ∑ t ∈ times A σ z, if travel z t ∈ E then 1 else (0:ℝ)
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [h,b.eq,mass,← integral_const_mul]
  refine ⟨b.left,integral_mono_ae b.right
    ((incident_int (block_compact ξ i) (faceWeight_cont ξ i j.smooth)).const_mul δ) ?_⟩
  filter_upwards [ae_restrict_mem ((block_compact ξ i).measurableSet.prod
    (measurableSet_Ioc.prod measurableSet_Ioc))] with s k
  have w : 0 ≤ faceWeight ξ X i s :=
    mul_nonneg (Gross.density_nonneg ξ i k.1.2.1 _) (norm_nonneg _)
  rw [weighted]
  by_cases q : Chart.mark X s ∈ E
  · rw [show g _ = _ from indicator_of_mem q _,mul_one,price,mul_comm δ]
    obtain ⟨t,h,m⟩ := q
    exact mul_le_mul_of_nonneg_left (max_le
      ((j.speed_eq m.symm).le.trans h.2) e.le) w
  rw [show g _ = _ from indicator_of_notMem q _,mul_zero]
  exact mul_nonneg e.le w

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
