/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxQuarter

/-! # All six launch laws have the same geometric quarter factor -/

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
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

structure IsotropicLaunch (μ : Measure Space) (m : ℝ) : Prop where
  finite : IsFiniteMeasure μ
  spherical : Spherical μ
  cut : ∀ᵐ x ∂μ, shellK m x ≤ 200

theorem zero_launch (m : ℝ) : IsotropicLaunch 0 m :=
  ⟨inferInstance,fun g => ⟨g.continuous.measurable,by simp⟩,by simp⟩

theorem launch (i : Fin 6) : IsotropicLaunch (initialLaw z i) (masses i) := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have r : 0 < Bosch.D := by norm_num [Bosch.D]
  have s : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  obtain ⟨g,h⟩ := fuel_laws a.ht z.d k
  fin_cases i
  · exact ⟨g.finite,g.spherical,survivorLaw_support a.ht r Collision.masses.1 (z.d.du _ k).1⟩
  · exact ⟨h.finite,h.spherical,survivorLaw_support a.ht s Collision.masses.2.1 (z.d.dv _ k).1⟩
  · change IsotropicLaunch (z.electronFlow 0) (restEnergy Bosch.electron)
    rw [z.electronFlow_eq k]
    have w := (z.profile_laws k).2
    exact ⟨w.finite,w.spherical,(z.control.profile k).support.mono
      (fun _ a => a.2.trans (by norm_num))⟩
  · change IsotropicLaunch (initialLaw z 3) _
    rw [(empty z).1]
    exact zero_launch _
  · change IsotropicLaunch (initialLaw z 4) _
    rw [(empty z).2.1]
    exact zero_launch _
  change IsotropicLaunch (initialLaw z 5) _
  rw [(empty z).2.2]
  exact zero_launch _

theorem launch_quarter (i : Fin 6) {n : Space} (p : ‖n‖ = 1)
    {w : Space → ℝ} (r : Radial w) (j : Measurable w)
    (b : Integrable w (initialLaw z i)) :
    half (initialLaw z i) (masses i) w n = moment z i w / 4 := by
  let : IsFiniteMeasure (initialLaw z i) := (launch z i).finite
  apply quarter (launch z i).spherical r j _ p
  exact b.mul_bdd (spherical_current (launch z i).spherical (masses_pos i)).1.norm.aestronglyMeasurable
    (c:=1) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ speed (masses i) x from norm_nonneg _)]
      exact (shell_bounds (masses_pos i) x).2)

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
