/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxIntegrated

/-! # Streaming current with the actual electric and magnetic forces -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

def term (e : ℝ) (i : Fin 6) (a h : Space → ℝ) (x : Space) (X : Values) (p : Space) :=
  a x * fderiv ℝ h p (accel e i p X) + h p * fderiv ℝ a x (V (masses i) p)

theorem stream (ca : ContDiff ℝ ∞ a) (ch : ContDiff ℝ ∞ h)
    (ht : t ∈ Icc (0:ℝ) 10) (e : ℝ) (i : Fin 6) (x : Space) (X : Values) :
    streaming masses (charges e) (trial i a h) t x X = place i (term e i a h x X) := by
  ext ⟨j,p⟩
  by_cases k : j = i
  · subst j
    let xx := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
    let pp := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
    have dx := (ca.differentiable (by simp) x).hasFDerivAt.comp (t,x,p) xx.hasFDerivAt
    have dp := (ch.differentiable (by simp) p).hasFDerivAt.comp (t,x,p) pp.hasFDerivAt
    have q : fderiv ℝ (fun z : ℝ × Point => a z.2.1 * h z.2.2) (t,x,p) = _ :=
      (dx.mul dp).fderiv
    simp only [place,ite_true]
    rw [Transport.streaming,kick_eq,(trial_near ht i a h x p).fderiv_eq,q]
    rfl
  have l : trial i a h j = 0 := by ext; simp [trial,k]
  simp [Transport.streaming,l,place,k]

theorem motion_eq (ca : ContDiff ℝ ∞ a) (ch : ContDiff ℝ ∞ h)
    (ht : t ∈ Icc (0:ℝ) 10) (e : ℝ) (i : Fin 6)
    (f : ℝ → Space → Cell) (x : Space) (X : Space → Values) :
    motion e X f (trial i a h) t x = sample i (term e i a h x (X x)) (f t x) := by
  rw [motion,stream ca ch ht,integralTest,placed,sample]

theorem term_outside (e : ℝ) (i : Fin 6) (x p : Space) (X : Values) (k : x ∉ tsupport a) :
    term e i a h x X p = 0 := by
  rw [term,image_eq_zero_of_notMem_tsupport k,fderiv_of_notMem_tsupport ℝ k]
  simp

theorem term_large (e : ℝ) (i : Fin 6) (x p : Space) (X : Values) (k : p ∉ tsupport h) :
    term e i a h x X p = 0 := by
  rw [term,image_eq_zero_of_notMem_tsupport k,fderiv_of_notMem_tsupport ℝ k]
  simp

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
