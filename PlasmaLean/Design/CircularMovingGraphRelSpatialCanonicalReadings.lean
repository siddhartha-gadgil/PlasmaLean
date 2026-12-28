/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalMoments

/-! # Invariance of every cut reading and measured history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W B : Set Space} {lo hi : ℝ}

/-- The work term in the meter depends only on its integral on the cut. -/
theorem Cuts.Meter.congr_work {S : Signals} {D : Set Space} {u : PulseVolume 10}
    {w : ℝ → Space → ℝ} (e : Meter D S u)
    (a : ∀ t ∈ Retain.I, mass D S.work t = mass D w t) :
    Meter D {S with work := w} u := by
  refine ⟨e.alpha,e.rad,e.fusion,e.aux,e.fuel,e.other,e.count,e.outward,?_⟩
  obtain ⟨f,r,k,d,b,T,H,L,Q,J,E⟩ := e.thermal
  exact ⟨f,r,k,d,b,T,H,L,fun t ht => (Q t ht).trans (a t ht),J,E⟩

/-- Equal integrated work at every cut leaves a passed history unchanged. -/
theorem Cuts.Passed.congr_work {S : Signals} {A O E : Set Space} {U : ℝ → Set Space}
    {n : Nested A O E B U} {f : Cuts.Thermal} {k : Finset (Fin 3 → ℤ)}
    {d : ℝ → ℝ → ℝ} {u : PulseHistory 10} {w : ℝ → Space → ℝ}
    (e : Passed n S f k L d u)
    (a : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, mass (U r) S.work t = mass (U r) w t) :
    Passed n {S with work := w} f k L d u := by
  have j := e.recorded
  exact ⟨⟨fun r hr => (j.meter r hr).congr_work (a r hr),j.heat,j.particles,j.fusion,j.dep⟩,
    e.electric_eq,e.profile,e.ledger,e.energy,e.performance⟩

namespace MeteredRun.Same
variable {D : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ}
    {z : MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ} (h : r.Same z)
include h

/-- All signals except the pointwise power of the electric field agree. -/
theorem signals : z.input.state.signals =
    {r.input.state.signals with work := z.input.state.signals.work} := by
  have count (i) : (r.system.u i).number = (z.system.u i).number := h.moment i _
  have flux (i) : r.system.flux i = z.system.flux i := h.transport i _
  have lab : r.system.lab = z.system.lab :=
    Finset.sum_congr rfl (fun i _ => h.moment i _)
  have heat : r.system.rate = z.system.rate :=
    Finset.sum_congr rfl (fun i _ => h.transport i _)
  change z.system.signals (Operation.powers a.p P z.cells) =
    {r.system.signals (Operation.powers a.p P r.cells) with work := ∑ i, z.system.work i}
  simp only [SI.System.signals,h.cells,count,flux,lab,heat]

/-- Electric work integrates identically on every measurable vessel subset. -/
theorem work {U : Set Space} (m : MeasurableSet U)
    (e : U ⊆ Dilation.back (SI.light*Λ) ⁻¹' W) (t : ℝ) (ht : t ∈ Retain.I) :
    mass U r.input.state.signals.work t = mass U z.input.state.signals.work t := by
  have c : r.system.current = z.system.current := by
    have flux (i) : r.system.flux i = z.system.flux i := h.transport i _
    funext t x
    simp only [SI.System.current,flux]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem m,ae_restrict_of_ae (h.fields t ht)] with w hw q
  change (∑ i, r.system.work i) t w = (∑ i, z.system.work i) t w
  rw [r.system.total_work,z.system.total_work,(q (e hw)).1,c]

/-- Every history passed by one representative is passed by the other
on exactly the same grid, profiles, charge readout and cuts. -/
theorem passed {C₀ : ℝ}
    (p : PulsePlan x y (core v.R v.z) (core v.S v.w) W B lo hi C₀ Λ)
    {u : PulseHistory 10}
    (a : Passed p.labels.cuts r.input.state.signals r.system.meter p.grid (SI.light*Λ)
      (Cuts.electric p.U ε r.input.state.charge) u) :
    Passed p.labels.cuts z.input.state.signals z.system.meter p.grid (SI.light*Λ)
      (Cuts.electric p.U ε z.input.state.charge) u := by
  rw [h.signals,← h.meter,← h.charge]
  apply a.congr_work
  intro q hq
  have m := Ioc_subset_Icc_self hq
  apply h.work (p.labels.cuts.reg q m).op.measurableSet
  refine Subset.trans ?_ (subset_closure.trans p.labels.wall)
  rw [← p.labels.cuts.last]
  exact p.labels.cuts.mono m (right_mem_Icc.mpr zero_le_one) hq.2
end MeteredRun.Same

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
