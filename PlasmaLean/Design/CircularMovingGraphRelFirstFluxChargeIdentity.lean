/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxChargeMass

/-! # The net outward charge equals minus the accumulated charge in the cut -/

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

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
variable {t k area : ℝ}

theorem neutral_interval (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (s : D ⊆ vessel d (SI.light*Λ)) (a : t ∈ Icc 0 10) :
    ∑ i, charges 1 i * (∫ z in (0:ℝ)..t, Cuts.mass D (gain r i) z) = 0 := by
  have z (i : Fin 6) :
      IntervalIntegrable (fun x => charges 1 i * Cuts.mass D (gain r i) x) volume 0 t := by
    obtain ⟨M,_,b⟩ := counted r n i
    exact (b.source_int u s ⟨le_rfl,b.duration⟩ a).const_mul _
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (s:=Finset.univ) (fun i _ => z i)]
  refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => 0) ?_) (by simp)
  intro w hw
  rw [uIcc_of_le a.1] at hw
  exact neutral_mass r n u s (Icc_subset_Icc_right a.2 hw)

theorem net_export (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (s : D ⊆ vessel d (SI.light*Λ)) (a : t ∈ Icc 0 10) :
    1.602176634e-19 * (∑ i, charges 1 i * exported D (census r i) (gain r i) t) =
      -Cuts.mass D r.input.state.charge t := by
  have y := charge_mass r n u s (by norm_num : (0:ℝ) ∈ Icc 0 10)
  have h : Cuts.mass D r.input.state.charge 0 = 0 :=
    integral_eq_zero_of_ae (ae_restrict_of_ae (no_charge r n))
  rw [h] at y
  simp_rw [exported,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [neutral_interval r n u s a,add_zero,mul_sub,← y,← charge_mass r n u s a,zero_sub]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
