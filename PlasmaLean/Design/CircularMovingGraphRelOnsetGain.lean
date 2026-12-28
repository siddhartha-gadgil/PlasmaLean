/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetSupply

/-! # Measured gain with a nonzero auxiliary allowance and no initial photons -/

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

open Conduction

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



open Booster PhotonCost
theorem Record.boost_charge (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (cost : 64*M*χ ≤ 0.1) (ht : t ∈ Retain.I) :
    let a := Booster.aux env pχ x.control p.U
    Surcharge (o.history r) ((a 1).total t) := by
  intro a
  obtain ⟨p₀,e⟩ := price env pχ x.control p.U cost ht
  unfold a
  rw [e 1]
  exact surcharge rec p₀

/-- The nominal zero auxiliary-power target is replaced by the stated
peak-power limit. The original startup charge, reaction totals, fuel
histories, wall measurements and energy floor are retained. -/
theorem Record.boost_performance (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (cost : 64*M*χ ≤ 0.1) :
    let a := Booster.aux env pχ x.control p.U
    let h := revise (o.history r) a
    FinitePulsePerformance (Booster.spec p.labels.cuts.geometry
      (Booster.peak (axisTube (ρ/2) Λ) (32*M))) h ∧
    816.98/50.1 ≤ h.fusion.total 10 / inputAt h 10 ∧
    816.98/50.1 < (PulseEvents.literal h).fusion.total 10 / inputAt h 10 := by
  intro a h
  have ht : (10:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  have j := rec.boost_charge env pχ cost ht
  have k : ∀ u ∈ Ioc (0:ℝ) 1, p.U u ⊆ p.U 1 := by
    intro u hu
    rw [p.labels.cuts.last]
    exact p.labels.cuts.sub_E (Ioc_subset_Icc_self hu)
  obtain ⟨⟨tr,op⟩,_⟩ := rec.performance
  obtain ⟨q,g⟩ := Booster.performance tr op (admissible env pχ x.control p.U k)
    j rec.readings.margins.calibrated
  refine ⟨q,g,?_⟩
  unfold h
  rw [prefix_equal a (o.history r) ht j.nonnegative]
  exact j.gain_strict rec.readings.physical

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
