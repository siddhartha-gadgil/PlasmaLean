/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakChoose

/-! # One common kinetic budget for every sufficiently accurate meter -/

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

/-- The independent angular-diffusion estimate supplies the small
current fraction. The work estimate supplies the fixed support radius.
In particular the chosen device may predate the rate coefficients. -/
theorem Preset.joint (j : Preset x y P P₀ N Q)
    (current : AllWidths dev ε width ξ γ) (he : 0 < ε) (active : ∀ i, 0 < α i)
    (ql : Q < L) (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    {D : ℝ} (w : Winding dev.v dev.H 10 U₀ (Sheet.electricCost U₀ sheetConstant) D)
    (work : WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
      U₀ (Sheet.electricCost U₀ sheetConstant) X)
    {D₀ : ℝ} (bd : TraceBound dev.v dev.H dev.i dev.o dev.Ψ D₀)
    (enough : referenceCap (chargeUnit ε) P.A P₀ D₀ 10 P ≤ L)
    (al : cutoff (chargeUnit ε) P P₀ Q U₀ ≤ L)
    (large : referenceCap (chargeUnit ε) P.A P₀ D 10 P ≤ L) (hr : 0 < R) :
    Sections.PeakControl dev x y ε ξ P P₀ R N Q L
      (Sensors.radial _ j.radial F hi) (fun i s => α i/s^3) X := by
  have pos := fun i => (active i).le
  have sg := (cube_rates pos rfl L).2.2
  have prep : Conduction.PlanarResponse.Opening.Prepared dev x y ε P P₀ R N Q D₀ L j.radial F hi α :=
    ⟨he,hr,pos,ql,fl,bd,enough,j.settings ql fl hi,j.shared⟩
  obtain ⟨σ,pσ,cost⟩ := work.complete w j.shared j.hc ql al large j.radial fl hi
    (by norm_num) R (by intro i; fun_prop)
  obtain ⟨d,pd,all⟩ := current prep active
  refine ⟨min σ d,lt_min pσ pd,?_⟩
  filter_upwards [cost,all] with Λ b a amp h C m
  have k := b amp ⟨h.1,h.2.trans (min_le_left ..)⟩ m.run
  obtain ⟨I,_,o,sharp,raw,_⟩ := (a amp
    ((abs_of_nonneg h.1).trans_le (h.2.trans (min_le_right ..))) C m).2.1
  refine ⟨k,fun _ ht => k.closed w.cont sg m.traces ht,?_,?_⟩
  · exact fun t ht => (raw t ht).mono fun _ bound =>
      (Real.norm_eq_abs _).trans_lt (bound.trans_lt o)
  intro z hz
  have l := (sharp z hz).1
  refine ⟨fun t ht => (l.bound t ht).trans_lt o,?_⟩
  intro t ht u hu lt
  exact (l.interval ht hu lt).trans_lt (mul_lt_mul_of_pos_right o (sub_pos.mpr lt))

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
