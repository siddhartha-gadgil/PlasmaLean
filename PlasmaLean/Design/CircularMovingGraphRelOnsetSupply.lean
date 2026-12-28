/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetCeiling

/-! # Bounds for time integrals on measured cuts -/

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


namespace Booster

open Grey PhotonCost

open Conduction
variable {τ b Λ ρ t M χ : ℝ} {d : Device τ b}
    {G : Space → ℝ} {ε : ℝ}

theorem bounded (tube : MagneticTube d ρ Λ) : Bornology.IsBounded (axisTube ρ Λ) := by
  have p := mul_pos light_pos tube.scale
  have h := (mirrorAxis_compact.isBounded.thickening (δ:=ρ))
  rw [axisTube,← GraphMetric.Dilation.scaled_region p]
  exact (h.isCompact_closure.image (show Continuous (fun x : Space =>
    (SI.light*Λ) • x) by fun_prop)).isBounded.subset (image_mono subset_closure)

variable (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ) (c : Rel.Control)

def aux (U : ℝ → Set Space) (u : ℝ) :=
  power (medium c pχ env.continuous) (Grey.source c χ 0) (bounded env.cone.inner) (U u)

theorem admissible (U : ℝ → Set Space)
    (s : ∀ u ∈ Ioc (0:ℝ) 1, U u ⊆ U 1) :
    Admissible (aux env pχ c U) (peak (axisTube (ρ/2) Λ) (32*M)) := by
  let m := medium c pχ env.continuous
  let q := Grey.source c χ 0
  have pm : 0 < M := lt_of_lt_of_le (by norm_num) ((env.lower 0).trans (env.upper 0))
  have cap (t : ℝ) (h : t ∈ Retain.I) (z : Space) : m.boost q t z ∈ Icc 0 (32*M) := by
    have a := boost_rate c pχ env.continuous env.lower env.upper h z
    have nt : 0 ≤ t := h.1
    exact ⟨a.1,a.2.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))⟩
  have bd := bounded env.cone.inner
  refine ⟨fun _ h => budget bd (by positivity) (cap _ h) _,?_⟩
  intro u hu t ht
  exact ⟨(budget bd (by positivity) (cap _ ht) _).1,
    increasing bd (fun z => (cap t ht z).1) (s u hu)⟩

theorem price (U : ℝ → Set Space) (cost : 64*M*χ ≤ 0.1) (ht : t ∈ Retain.I) :
    let S := axisTube (ρ/2) Λ
    let y := (medium c pχ env.continuous).energyBoost (Grey.source c χ 0) t
    Preload d Λ S y ∧ ∀ u, (aux env pχ c U u).total t = PhotonCost.debit S y (U u) := by
  intro S y
  have cy : Continuous y := ((medium c pχ env.continuous).energy_continuous
    (Grey.source c χ 0)).comp (show Continuous (fun z : Space => (t,z)) by fun_prop)
  have a : Preload d Λ S y := by
    apply tube_preload env.cone.inner cy.measurable
    intro z _
    have v := boost_cost c pχ env.continuous env.lower env.upper ht z
    exact ⟨v.1,v.2.trans cost⟩
  exact ⟨a,fun u => (total _ _ _ _ ht.1).trans (a.debit_eq (U u)).symm⟩

end Booster

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
