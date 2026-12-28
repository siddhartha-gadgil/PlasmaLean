/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyRay

/-! # Continuous dependence of the retarded solution on the ray -/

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


namespace Grey


variable {X : Type} [TopologicalSpace X] {a j : X → ℝ → ℝ}
    {seed f : X → ℝ}

theorem depth_param (ha : Continuous (Function.uncurry a)) (h : Continuous f) :
    Continuous (fun x => depth (a x) (f x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=0) (μ:=volume) ha h

theorem depth_pair (ha : Continuous (Function.uncurry a)) :
    Continuous (fun x : X × ℝ => depth (a x.1) x.2) :=
  depth_param (a:=fun x : X × ℝ => a x.1)
    (ha.comp (show Continuous (fun x : (X × ℝ) × ℝ => (x.1.1,x.2)) by fun_prop))
    continuous_snd

theorem along_param (ha : Continuous (Function.uncurry a))
    (hj : Continuous (Function.uncurry j)) (hs : Continuous seed) (h : Continuous f) :
    Continuous (fun x => along (a x) (j x) (seed x) (f x)) := by
  have g : Continuous (Function.uncurry
      (fun (x : X) t => Real.exp (depth (a x) t) * j x t)) :=
    (depth_pair ha).rexp.mul hj
  exact (depth_param ha h).neg.rexp.mul (hs.add (depth_param g h))

/-- A continuous grey (frequency integrated) medium in physical time
and space. No sign or equilibrium hypotheses are implicit. -/
structure Medium where
  rate : ℝ → Space → ℝ
  emission : ℝ → Space → ℝ
  ca : Continuous (Function.uncurry rate)
  cj : Continuous (Function.uncurry emission)

namespace Medium

variable (m : Medium)

/-- Incoming solution labeled by launch position and velocity. -/
def beam (b : ℝ) (x v : Space) :=
  along (fun s => m.rate s (x + s • v)) (fun s => m.emission s (x + s • v)) b

def intensity (b t : ℝ) (z v : Space) := m.beam b (z - t • v) v t

theorem continuous_beam (b : ℝ) {x v : X → Space} (cx : Continuous x) (cv : Continuous v)
    (h : Continuous f) : Continuous (fun y => m.beam b (x y) (v y) (f y)) := by
  have e : Continuous (fun w : X × ℝ => (w.2,x w.1 + w.2 • v w.1)) := by fun_prop
  exact along_param (a:=fun y t => m.rate t (x y + t • v y))
    (j:=fun y t => m.emission t (x y + t • v y))
    (m.ca.comp e) (m.cj.comp e) continuous_const h

theorem continuous_intensity (b : ℝ) {z v : X → Space} (cz : Continuous z)
    (cv : Continuous v) (h : Continuous f) :
    Continuous (fun y => m.intensity b (f y) (z y) (v y)) :=
  m.continuous_beam b (cz.sub (h.smul cv)) cv h

theorem on_ray (b t : ℝ) (x v : Space) :
    m.intensity b t (x + t • v) v = m.beam b x v t := by
  rw [intensity,add_sub_cancel_right]

theorem transport (b t : ℝ) (x v : Space) :
    HasDerivAt (fun s => m.intensity b s (x+s • v) v)
      (m.emission t (x+t • v) - m.rate t (x+t • v) * m.intensity b t (x+t • v) v) t := by
  have e : Continuous (fun s : ℝ => (s,x + s • v)) := by fun_prop
  simp_rw [on_ray]
  exact equation (a:=fun s => m.rate s (x + s • v))
    (j:=fun s => m.emission s (x + s • v)) (m.ca.comp e) (m.cj.comp e) b t

theorem launch (b : ℝ) (z v : Space) : m.intensity b 0 z v = b := initial _ _ _

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
