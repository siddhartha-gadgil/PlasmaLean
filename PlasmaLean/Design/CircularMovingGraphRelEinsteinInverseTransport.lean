/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseSlope

/-! # Grey transport from a spatially variable launch stock -/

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


namespace Brightness

open Bath.Burn.Rel.Einstein Grey
namespace Tint

open Bath


variable (m : Medium) (q : Space → ℝ)

def ray (t : ℝ) (z v : Space) := m.intensity (q (z - t • v)) t z v

def mean (t : ℝ) (z : Space) := ∫ n, ray m q t z (Grey.velocity n) ∂isotropic

def loss (t : ℝ) (z : Space) := m.emission t z - m.rate t z * mean m q t z

theorem launch (z v : Space) : ray m q 0 z v = q z := by simp [ray,Medium.launch]

theorem initial (z : Space) : mean m q 0 z = q z := by simp [mean,launch]

theorem equation (t : ℝ) (x v : Space) :
    HasDerivAt (fun s => ray m q s (x+s • v) v)
      (m.emission t (x+t • v) - m.rate t (x+t • v) * ray m q t (x+t • v) v) t := by
  simp only [ray,add_sub_cancel_right]
  exact m.transport _ t x v

theorem continuous_ray {X : Type} [TopologicalSpace X] (cq : Continuous q)
    {z v : X → Space} {f : X → ℝ} (cz : Continuous z) (cv : Continuous v)
    (h : Continuous f) : Continuous (fun y => ray m q (f y) (z y) (v y)) := by
  let x : X → Space := fun y => z y - f y • v y
  have cx : Continuous x := cz.sub (h.smul cv)
  have e : Continuous (fun w : X × ℝ => (w.2,x w.1 + w.2 • v w.1)) := by fun_prop
  exact along_param (a:=fun y t => m.rate t (x y + t • v y))
    (j:=fun y t => m.emission t (x y + t • v y))
    (m.ca.comp e) (m.cj.comp e) (cq.comp cx) h

variable (cq : Continuous q) {z : Space} {R : ℝ}
  (b : ∀ t ∈ Icc (0:ℝ) 10, ∀ n, ‖ray m q t z (Grey.velocity n)‖ ≤ R)

include cq b

theorem integrable {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    Integrable (fun n => ray m q t z (Grey.velocity n)) isotropic :=
  .of_bound (continuous_ray m q cq continuous_const velocity_cont continuous_const).aestronglyMeasurable
    R (ae_of_all _ (b t ht))

theorem mean_cont : ContinuousOn (fun t => mean m q t z) (Icc (0:ℝ) 10) :=
  continuousOn_of_dominated
    (F:=fun t n => ray m q t z (Grey.velocity n)) (μ:=isotropic)
    (fun _ _ => (continuous_ray m q cq continuous_const velocity_cont
      continuous_const).aestronglyMeasurable)
    (fun _ h => ae_of_all _ (b _ h))
    (integrable_const R) (ae_of_all _ fun _ =>
      (continuous_ray m q cq continuous_const continuous_const continuous_id).continuousOn)

theorem loss_cont : ContinuousOn (fun t => loss m q t z) (Icc (0:ℝ) 10) := by
  have cz : Continuous (fun t : ℝ => (t,z)) := by fun_prop
  exact (m.cj.comp cz).continuousOn.sub ((m.ca.comp cz).continuousOn.mul (mean_cont m q cq b))

theorem power_balance {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ n, m.emission t z - m.rate t z * ray m q t z (Grey.velocity n) ∂isotropic) =
      loss m q t z := by
  rw [integral_sub (integrable_const _) ((integrable m q cq b ht).const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  rfl


end Tint

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
