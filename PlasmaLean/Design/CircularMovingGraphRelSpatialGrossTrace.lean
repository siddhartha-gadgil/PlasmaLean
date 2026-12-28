/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossChart

/-! # The locally constant phase representative on the marked surfaces -/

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
open scoped ContDiff ENNReal


namespace Gross
open Column

variable {a : Rel.Kernel.Preparation} {c : ℝ} (x : Rel.Kernel.Zone a c 1)

/-- SI number per cubic metre per momentum volume, with momenta in keV/c. -/
def density (i : Fin 4) (z : ℝ × Space) :=
  10^20 * (inventory x i.castSucc.castSucc).f z.1 z.2

theorem density_cont (i : Fin 4) : Continuous (density x i) :=
  continuous_const.mul (inventory x i.castSucc.castSucc).smooth.continuous

theorem density_support (i : Fin 4) : HasCompactSupport (density x i) :=
  (inventory x i.castSucc.castSucc).compact.mul_left

theorem density_nonneg (i : Fin 4) {t : ℝ} (ht : t ∈ I) (p : Space) :
    0 ≤ density x i (t,p) :=
  mul_nonneg (by positivity) ((inventory x i.castSucc.castSucc).nonneg _ ht _)

def phase (i : Fin 4) (t : ℝ) : Measure Space :=
  volume.withDensity (fun p => ENNReal.ofReal (density x i (t,p)))

theorem phase_eq (i : Fin 4) {t : ℝ} (ht : t ∈ I) :
    phase x i t = ENNReal.ofReal (10^20*(1:ℝ)) • SI.population x ht i := by
  let j := i.castSucc.castSucc
  have := Operation.finite x ht i
  have m : Measurable (fun p => ENNReal.ofReal ((inventory x j).f t p)) :=
    (inventory x j).smooth_at t |>.continuous.measurable.ennreal_ofReal
  rw [← Operation.population x ht i,← (inventory x j).law ht,
    Kernel.Local.populationLaw,← withDensity_smul _ m]
  apply withDensity_congr_ae
  filter_upwards with p
  simp only [density,mul_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10^20)]
  rfl

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- The phase measure of the actual system is constant in an open set
containing both marked tori at each time. This directly supplies its trace
from both sides and avoids choosing arbitrary values on a null surface. -/
theorem quiet (p : 0 < Λ) {t : ℝ} (ht : t ∈ I) :
    ∀ᵐ z ∂volume.restrict (quietCore v (SI.light*Λ)), ∀ i,
      SI.phase (r.system.u i) t z = phase x i t := by
  filter_upwards [ae_restrict_mem (quiet_open v (mul_pos light_pos p)).measurableSet,
    ae_restrict_of_ae (r.valid.locality.clear t ht)] with z hz h i
  have e : z ∉ collar v (SI.light*Λ) (SI.light*13) :=
    fun bad => hz.2 (cthickening_mono
      (mul_le_mul_of_nonneg_left (by norm_num : (13:ℝ) ≤ 23) light_pos.le) _ bad)
  obtain ⟨f,g⟩ := collar_iff.mp e
  exact (((h f g).first hz.1).fixed i).trans (phase_eq x i ht).symm

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
