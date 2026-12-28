/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStill

/-! # Every measured cut contained in the quiet region has zero signed transport -/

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


namespace Device

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}


variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

theorem Record.still (rec : d.Record p o draw E₀ B₀ Z F r) {u : ℝ}
    (hu : u ∈ Ioc (0:ℝ) 1) (sub : p.U u ⊆ quietCore d.v (SI.light*Λ)) :
    Still (p.U u) r.input.state.signals (o.history r) u := by
  have m := rec.readings.passed.recorded.meter u hu
  have reg := p.labels.cuts.reg u (Ioc_subset_Icc_self hu)
  have q {t : ℝ} (ht : t ∈ I) := MeteredRun.quiet_flux (r := r) reg sub ht
  obtain ⟨n,rj,rq⟩ := rec.budgets u hu
  apply Meter.still m reg _ rj rq
  · intro i t ht
    exact (q ht).mono fun z h => (h (position i)).1
  · intro t ht
    change ∀ᵐ z ∂volume.restrict (p.U u), r.system.rate t z = 0
    filter_upwards [q ht] with z h
    simp only [SI.System.rate,Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h i).2
  · intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    change (∑ i, r.system.work i) t z = 0
    rw [r.system.total_work,(rec.protected_core.balanced t ht).1 (sub hz)]
    simp
  intro t ht
  have h := (n t ht _).mpr rfl
  apply h.zero reg
  rw [rec.field]
  exact (rec.protected_core.balanced t ht).1.mono sub

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
