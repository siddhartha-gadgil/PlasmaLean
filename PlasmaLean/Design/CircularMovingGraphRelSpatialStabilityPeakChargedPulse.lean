/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakChargedWidths

/-! # Actual survey witnesses with no lower bound on neutron scattering -/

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

theorem Preset.charged (j : Preset x y P P₀ N Q)
    (full : CompleteWall dev.a pulsePermeability β dev.v dev.H)
    (jump : Jump dev.v dev.H dev.i dev.o dev.Ψ U₀)
    (current : ChargedWidths dev ε width ξ γ)
    (he : 0 < ε) (pos : ∀ i, 0 ≤ α i) (active : ∀ i, i ≠ 5 → 0 < α i)
    (work : WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
      U₀ (Sheet.electricCost U₀ sheetConstant) X) :
    MeasuredRates dev x y ε width ξ γ α P P₀ N Q X (physical (chargeUnit ε) P₀ Q X)
      j.radial := by
  obtain ⟨D,⟨w⟩⟩ := Sections.universal_winding dev full jump
  obtain ⟨D₀,bd⟩ := SheetRun.trace_bound dev.wall
  obtain ⟨R,hr,r⟩ := j.complete (full.1.2 x y (chargeUnit ε)) dev.wall w.bd w.mem w.cont w.far
  refine ⟨R,hr,?_⟩
  filter_upwards [r α pos,eventually_ge_atTop (cutoff (chargeUnit ε) P P₀ Q U₀),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D 10 P),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D₀ 10 P)] with L run al dl enough
  refine ⟨run.1,?_⟩
  intro F fl hi
  have prep : Conduction.PlanarResponse.Opening.Prepared dev x y ε P P₀ R N Q D₀ L j.radial F hi α :=
    ⟨he,hr,pos,run.1,fl,bd,enough,j.settings run.1 fl hi,j.shared⟩
  obtain ⟨σ,pσ,cost⟩ := work.complete w j.shared j.hc run.1 al dl j.radial fl hi
    (by norm_num) R (by intro i; fun_prop)
  obtain ⟨δ,pδ,readings⟩ := current prep active
  have peak : Sections.RateControl dev x y ε width ξ γ P P₀ R N Q L
      (Sensors.radial _ j.radial F hi) α X := by
    refine ⟨min σ δ,lt_min pσ pδ,?_⟩
    filter_upwards [cost,readings] with Λ c g amp h C m
    have k := c amp ⟨h.1,h.2.trans (min_le_left ..)⟩ m.run
    obtain ⟨all,point,ae⟩ := g amp
      ((abs_of_nonneg h.1).trans_le (h.2.trans (min_le_right ..))) C m
    exact ⟨k,fun _ ht => k.closed w.cont (cube_rates pos rfl L).2.2 m.traces ht,
      all,ae,fun _ => point⟩
  refine ⟨peak,?_⟩
  intro θ fit minD e b' z f η pe pb pz pf pη
  exact j.record fit he pos run.1 fl hi peak (run.2 F fl hi)
    minD pe pb pz pf pη


end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
