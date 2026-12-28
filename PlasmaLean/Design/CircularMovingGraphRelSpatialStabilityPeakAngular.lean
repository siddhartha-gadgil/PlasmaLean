/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakRates

/-! # All widths under the physical momentum estimate, including collisionless launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays


open Pulse SheetRun Cuts PhaseData Contract Rel.Transfer
open Conduction Conduction.PlanarResponse.Opening MeteredRun

namespace Stability.Peak

variable {τ β c ε θ γ width ξ : ℝ}
    {dev : Device τ β} {x : Rel.Kernel.Zone dev.a c 1} {y : Rel.Kernel.Zone dev.a c 0.9}


open Spatial
open Column.Change.Kato

variable {P : Parameters} {P₀ R N Q L F U₀ X A : ℝ} {α : Fin 6 → ℝ}


open ConeGeometry

variable {κ : ℝ≥0} {ρ : ℝ}

theorem Preset.rates (j : Preset x y P P₀ N Q)
    (current : Conduction.PlanarResponse.Opening.Protected dev ε width ξ γ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents dev κ ρ ε Λ)
    (he : 0 < ε) (pξ : 0 < ξ) (pos : ∀ i, 0 ≤ α i)
    (sh : PolarShape κ ρ dev.v dev.H) (pr : 0 < ρ)
    (high : Sections.chargeThreshold ρ ε ξ
      (Sections.stripPrice κ ρ ε P N (physical (chargeUnit ε) P₀ Q X)) < dev.l)
    (ql : Q < L) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    {D : ℝ} (w : Winding dev.v dev.H 10 U₀ (Sheet.electricCost U₀ sheetConstant) D)
    (work : WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
      U₀ (Sheet.electricCost U₀ sheetConstant) X)
    {D₀ : ℝ} (bd : TraceBound dev.v dev.H dev.i dev.o dev.Ψ D₀)
    (enough : referenceCap (chargeUnit ε) P.A P₀ D₀ 10 P ≤ L)
    (al : cutoff (chargeUnit ε) P P₀ Q U₀ ≤ L)
    (large : referenceCap (chargeUnit ε) P.A P₀ D 10 P ≤ L) (hr : 0 < R) :
    Sections.RateControl dev x y ε width ξ γ P P₀ R N Q L
      (Sensors.radial _ j.radial F hi) α X := by
  have sg := (cube_rates pos rfl L).2.2
  have prep : Conduction.PlanarResponse.Opening.Prepared dev x y ε P P₀ R N Q D₀ L j.radial F hi α :=
    ⟨he,hr,pos,ql,fl,bd,enough,j.settings ql fl hi,j.shared⟩
  obtain ⟨σ,pσ,cost⟩ := work.complete w j.shared j.hc ql al large j.radial fl hi
    (by norm_num) R (by intro i; fun_prop)
  obtain ⟨d,pd,all⟩ := current prep
  have continuous : ∀ᶠ Λ : ℝ in atTop, (∀ i, i ≠ 5 → 0 < α i) → ∀ {C amp : ℝ}
      (m : MeteredRun dev.v dev.H x y ε P P₀ R N Q L (Sensors.radial _ j.radial F hi)
        (fun i s => α i/s^3) dev.W C Λ amp), Sections.ContinuousSections m := by
    by_cases active : ∀ i, i ≠ 5 → 0 < α i
    · filter_upwards [Sections.charged_sections dev.cap he j.radial ql pos active]
        with Λ k _ C amp m using k m
    exact Eventually.of_forall (fun _ h => (active h).elim)
  refine ⟨min σ d,lt_min pσ pd,?_⟩
  filter_upwards [cost,all,law,continuous,eventually_ge_atTop 1] with Λ b a ctrl ct pl amp h C m
  have k := b amp ⟨h.1,h.2.trans (min_le_left ..)⟩ m.run
  have upper := a amp ((abs_of_nonneg h.1).trans_le (h.2.trans (min_le_right ..))) C m
  have time := (ctrl sg m).1
  have read := Sections.physical_widths k.late sg he sh pr pl pξ high time upper
  have p := zero_lt_one.trans_le pl
  exact ⟨k,fun _ ht => k.closed w.cont sg m.traces ht,read,time.typical he p read.2.1,
    fun h => (ct h m).points he p read⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
