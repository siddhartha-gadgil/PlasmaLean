/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAccuracy

/-! # Calibrated gain and alpha reserve with the measured denominator -/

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


/-- The count is the nominal count on the occupied volume. The prefix
reserve uses the 3500 keV allowance per accepted fusion event. -/
structure MeasuredMargins (count : ℝ) (h : PulseHistory 10) : Prop where
  positive : 0 < count
  startup : (h.startupAbsorbed : ℝ) = 50*Fusion.keV*count
  auxiliary : ∀ r ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, (h.volume r).aux.total t = 0
  release : 816.98*Fusion.keV*count ≤ h.fusion.total 10
  denominator : 0 < (h.startupAbsorbed : ℝ)+(h.volume 1).aux.total 10
  calibrated : 16.3396 ≤ h.fusion.total 10 /
    ((h.startupAbsorbed : ℝ)+(h.volume 1).aux.total 10)
  reserve : ∀ t ∈ Retain.I, 0.00004*Fusion.keV*count*t ≤
    Fusion.alphaEnergy/Fusion.fusionEnergy*h.fusion.total t - (h.volume 1).alphaDep.total t
  slack : ∀ t ∈ Ioc (0:ℝ) 10, (h.volume 1).alphaDep.total t <
    Fusion.alphaEnergy/Fusion.fusionEnergy*h.fusion.total t

variable {g : Burn.Operating.Geometry} {a₁ a₂ : Retain.Reference} {ρ : ℝ}
    {h : PulseHistory 10}

theorem measured_margins (e : Retain.SpatialErrors g a₁ a₂ ρ h)
    (l : Retain.SpatialLedger g ρ h) : MeasuredMargins (g.count ρ) h := by
  have pc := Retain.design_count_pos g e.cut
  have d := (e.absorbed_gain l).1
  have aux := fun r hr t ht => Retain.zero_prefix (l.auxiliary r hr) (t:=t) ht
  refine ⟨pc,l.preparation,aux,e.yield,d,(le_div_iff₀ d).mpr ?_,fun _ => e.reserve,?_⟩
  · rw [l.preparation,aux 1 Retain.full_cut 10 (by constructor <;> norm_num),add_zero]
    linarith only [e.yield]
  intro t ht
  have j : 0 < Fusion.keV := by norm_num [Fusion.keV]
  have q : 0 < 0.00004*Fusion.keV*g.count ρ*t :=
    mul_pos (mul_pos (mul_pos (by norm_num) j) pc) ht.1
  exact sub_pos.mp (q.trans_le (e.reserve (Ioc_subset_Icc_self ht)))

theorem PulsePlan.Accurate.margins {A O W B : Set Space} {lo hi C Λ : ℝ}
    {p : PulsePlan x y A O W B lo hi C Λ} {ha : a.Sharp} (m : p.Accurate ha)
    {u : SI.Input (Dilation.back (SI.light*Λ) ⁻¹' W)} {d : ℝ → ℝ → ℝ}
    (e : u.Valid x y (Dilation.back (SI.light*Λ) ⁻¹' A)
      (Dilation.back (SI.light*Λ) ⁻¹' O) (SI.light*13) C ε)
    (k : Passed p.labels.cuts u.state.signals u.thermal.meter p.grid (SI.light*Λ) d h) :
    MeasuredMargins (p.labels.cuts.geometry.count (occupied
      (Dilation.back (SI.light*Λ) ⁻¹' O) p.E)) h :=
  measured_margins (m e k) k.ledger

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
