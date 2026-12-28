/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCadlagHistories

/-! # Exact position–momentum reference measure for each prescribed time -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {φ ψ : Space → ℝ} {r s : ℝ}

def phaseBox (D : Set Space) (y : SI.System W) (i : Fin 4) : Measure PairSpace :=
  (volume.restrict D).prod (cap (y.u i).R)

def density (y : SI.System W) (i : Fin 4) (h : Space → ℝ) (t : ℝ) (z : PairSpace) :=
  part (y.u i).f h t z.1 z.2

def phaseStock (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) (t : ℝ) :=
  (phaseBox D y i).withDensity (fun z => ENNReal.ofReal (density y i h t z))

theorem density_meas (y : SI.System W) (i : Fin 4) (m : ContDiff ℝ ∞ h) (t : ℝ) :
    Measurable (density y i h t) :=
  ((y.u i).parts m).meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem density_nonneg (D : Set Space) (y : SI.System W) (i : Fin 4)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) (t : ℝ) :
    ∀ᵐ z ∂phaseBox D y i, 0 ≤ density y i h t z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (density_meas y i m t))).mpr
  filter_upwards with x
  filter_upwards [(y.u i).bd t x] with p z
  exact mul_nonneg (b p) z.1.1

theorem observed_stock (D : Set Space) (y : SI.System W) (i : Fin 4)
    (m : ContDiff ℝ ∞ h) (b : ∀ p, 0 ≤ h p) (t : ℝ) :
    (Splice.observed D (cloud y i h) t).map forget = phaseStock D y i h t := by
  have k : Law ((y.u i).moment h) (Windows.flow y i h) (cloud y i h) :=
    weighted_law y i m b
  ext U l
  rw [Measure.map_apply forget_meas l,observed_apply k (l.preimage forget_meas),
    phaseStock,withDensity_apply _ l,← lintegral_indicator l,
    phaseBox,lintegral_prod _ (((density_meas y i m t).ennreal_ofReal.indicator l).aemeasurable)]
  apply lintegral_congr
  intro x
  simp only [cloud,tagged,capMass]
  have u := (l.preimage forget_meas).preimage (measurable_prodMk_left (x:=x))
  rw [Measure.map_apply measurable_prodMk_left u,withDensity_apply _
    (u.preimage measurable_prodMk_left),← lintegral_indicator (u.preimage measurable_prodMk_left)]
  apply lintegral_congr
  intro p
  by_cases e : (x,p) ∈ U
  · have d : p ∈ Prod.mk i ⁻¹' Prod.mk x ⁻¹' forget ⁻¹' U := e
    rw [indicator_of_mem e,indicator_of_mem d]
    rfl
  have d : p ∉ Prod.mk i ⁻¹' Prod.mk x ⁻¹' forget ⁻¹' U := e
  rw [indicator_of_notMem e,indicator_of_notMem d]

def pointPair (i : Fin 4) (t : ℝ) (u : Tree.Path D) := (walk u t,carried i u t)

theorem pointPair_meas (D : Set Space) (i : Fin 4) (t : ℝ) :
    Measurable (pointPair (D:=D) i t) :=
  forget_meas.comp (jointPoint_meas D i t)

theorem CadlagHistories.pairs (p : CadlagHistories D y i h R) (k : t ∈ I) :
    (R.restrict (present birth death t)).map (pointPair i t) = phaseStock D y i h t := by
  rw [← observed_stock D y i p.smooth p.nonneg t,← p.slice_iff.mp (p.all_times t k),
    frame,Measure.map_map forget_meas (jointPoint_meas _ _ _)]
  rfl


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
