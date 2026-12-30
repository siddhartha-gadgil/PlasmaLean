/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerBlock

/-! # Exact occupation integrals through a protected spatial window -/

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

variable {B : Set Space}

theorem positive_local (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (m : MeasurableSet B)
    (q : B ⊆ protectedSI v W w Λ) (a : B ⊆ D)
    {g : Kinetic.State → ℝ} (c : Continuous g) (z : ∀ s, s.2.1 ∉ B → g s = 0) :
    (∫⁻ s, ENNReal.ofReal (g s) ∂Kinetic.occupied D r.system i 0 10) =
      ∫⁻ u in block x i ×ˢ B, ENNReal.ofReal (Gross.density x i u.1 * g (point u)) := by
  rw [Kinetic.Joint.Renewal.full_occupation reg _ _ c.measurable.ennreal_ofReal,
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (a:=(0:ℝ)) (b:=10) (μ:=volume)),
    lsections x i c]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have e : Continuous (fun y : Space × Space => Gross.density x i (t,y.1) * g (t,y.2,y.1)) := by
    have k := Gross.density_cont x i
    fun_prop
  rw [Crossing.snapshot _ _ _ _ c.measurable.ennreal_ofReal,
    lintegral_lintegral_swap e.measurable.ennreal_ofReal.aemeasurable,
    ← Measure.restrict_restrict_of_subset a,← lintegral_indicator m]
  apply lintegral_congr
  intro u
  by_cases w : u ∈ B
  · have hρ : Continuous (fun p : Space => Gross.density x i (t,p)) := by
      have k := Gross.density_cont x i
      fun_prop
    have hg : Continuous (fun p : Space => g (t,u,p)) := by fun_prop
    rw [r.phase_quiet h ht (q w) i,indicator_of_mem w,Gross.phase,
      lintegral_withDensity_eq_lintegral_mul volume hρ.measurable.ennreal_ofReal
        hg.measurable.ennreal_ofReal]
    apply lintegral_congr
    intro p
    rw [ENNReal.ofReal_mul (Gross.density_nonneg x i ht p),Pi.mul_apply]
  rw [indicator_of_notMem w]
  simp [show ∀ p, g (t,u,p) = 0 from fun p => z _ w]

theorem local_integral (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (k : IsCompact B)
    (q : B ⊆ protectedSI v W w Λ) (a : B ⊆ D)
    {g : Kinetic.State → ℝ} (c : Continuous g) (z : ∀ s, s.2.1 ∉ B → g s = 0)
    (j : Integrable g (Kinetic.occupied D r.system i 0 10)) :
    (∫ s, g s ∂Kinetic.occupied D r.system i 0 10) =
      ∫ u in block x i ×ˢ B, Gross.density x i u.1 * g (point u) := by
  have e : Continuous (fun u : Slice => Gross.density x i u.1 * g (point u)) :=
    ((Gross.density_cont x i).comp continuous_fst).mul (c.comp point_cont)
  have b := e.continuousOn.integrableOn_compact (μ:=volume) ((block_compact x i).prod k)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part j,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part b,
    positive_local r h reg k.measurableSet q a c z,
    positive_local (g:=fun a => -g a) r h reg k.measurableSet q a c.neg
      (fun s l => by simp [z s l])]
  simp only [mul_neg]

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
