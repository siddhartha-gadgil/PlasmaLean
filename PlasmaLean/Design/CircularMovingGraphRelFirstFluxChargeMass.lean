/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxNoInitialCharge

/-! # The measured charge and conserved charge source on a bounded cut -/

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

theorem source_section (p : Balance W H M ρ S J) (u : Cuts.Regular D)
    (s : D ⊆ W) (a : t ∈ Icc 0 H) : IntegrableOn (S t) D := by
  have m : Measurable (S t) := p.measurable.comp (measurable_const.prodMk measurable_id)
  exact IntegrableOn.of_bound u.bd.measure_lt_top m.aestronglyMeasurable M
    (ae_restrict_of_ae_restrict_of_subset s (p.source _ a))

theorem charge_mass (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (s : D ⊆ vessel d (SI.light*Λ)) (a : t ∈ Icc 0 10) :
    Cuts.mass D r.input.state.charge t =
      1.602176634e-19 * ∑ i, charges 1 i * Cuts.mass D (census r i) t := by
  have z (i : Fin 6) : IntegrableOn (fun x => charges 1 i * census r i t x) D := by
    obtain ⟨M,_,b⟩ := counted r n i
    obtain ⟨m,h⟩ := b.density t a
    exact (IntegrableOn.of_bound u.bd.measure_lt_top m.aestronglyMeasurable M
      (ae_restrict_of_ae_restrict_of_subset s h)).const_mul _
  rw [Cuts.mass]
  simp_rw [signed_census r t,integral_const_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => z i)]
  simp only [integral_const_mul,Cuts.mass]

theorem neutral_mass (n : ∀ j, 0 ≤ α j) (u : Cuts.Regular D)
    (s : D ⊆ vessel d (SI.light*Λ)) (a : t ∈ Icc 0 10) :
    ∑ i, charges 1 i * Cuts.mass D (gain r i) t = 0 := by
  have z (i : Fin 6) : IntegrableOn (fun x => charges 1 i * gain r i t x) D := by
    obtain ⟨M,_,b⟩ := counted r n i
    exact (source_section b u s a).const_mul _
  simp_rw [Cuts.mass,← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun i _ => z i)]
  exact integral_eq_zero_of_ae (ae_of_all _ (neutral_source r t))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
