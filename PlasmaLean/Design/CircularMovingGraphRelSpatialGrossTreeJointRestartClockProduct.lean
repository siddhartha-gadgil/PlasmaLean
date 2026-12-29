/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartWork

/-! # Sampling the earlier record before an independent clock -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

abbrev Drawn := (Enlarged × Run) × ℝ

def pairAt (z : Drawn) : Arc × Run := ((z.1.1,z.2),z.1.2)

def admitted : Set Drawn := pairAt ⁻¹' (Prod.fst ⁻¹' forward)

def frame (r : Arc) := filing r ∘ pairAt

theorem pairAt_meas : Measurable pairAt :=
  (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

theorem admitted_meas : MeasurableSet admitted :=
  pairAt_meas (measurable_fst forward_meas)

theorem frame_meas (r : Arc) : Measurable (frame r) := (filing_meas r).comp pairAt_meas

theorem exchange_clock [IsFiniteMeasure F] (G : Kernel State Run) [IsMarkovKernel G] :
    ((tagged F G).prod clock).map pairAt =
      ((enlargedLaw F).prod clock) ⊗ₘ G.comap start start_meas := by
  have := tagged_finite F G
  ext V m
  let f := V.indicator (1 : Arc × Run → ℝ≥0∞)
  have k : Measurable f := measurable_const.indicator m
  have b : Measurable (fun p : Drawn => f (pairAt p)) := k.comp pairAt_meas
  have e : Measurable (fun z : Enlarged × Run => ∫⁻ t, f (pairAt (z,t)) ∂clock) :=
    b.lintegral_prod_right
  have l : Measurable (fun x : Arc => ∫⁻ h, f (x,h) ∂G.comap start start_meas x) :=
    Measurable.lintegral_kernel_prod_right (f:=fun x h => f (x,h)) k
  rw [← lintegral_indicator_one m,
    ← lintegral_indicator_one (μ:=((enlargedLaw F).prod clock) ⊗ₘ _) m,
    lintegral_map k pairAt_meas,lintegral_prod _ b.aemeasurable,
    tagged,Measure.lintegral_compProd e,Measure.lintegral_compProd k,
    lintegral_prod _ l.aemeasurable]
  apply lintegral_congr
  intro z
  have w : Measurable (fun p : Run × ℝ => f ((z,p.2),p.1)) :=
    k.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  exact lintegral_lintegral_swap (μ:=G (initialPhase z)) (ν:=clock)
    (f:=fun h t => f ((z,t),h)) w.aemeasurable
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
