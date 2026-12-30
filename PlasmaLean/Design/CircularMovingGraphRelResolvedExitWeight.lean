/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitMarked

/-! # Energy weighting of the positive spatial variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Cone

def weighted (i : Fin 4) (f : Space → ℝ) (s : Gross.Tree.Kinetic.State) :=
  ENNReal.ofReal (SI.kinetic i s.2.2) * charge i f s

theorem weighted_meas {f : Space → ℝ} (c : ContDiff ℝ 1 f) : Measurable (weighted i f) :=
  ((SI.smooth i).continuous.measurable.comp measurable_snd.snd).ennreal_ofReal.mul (charge_meas c)

theorem constant_energy (p : Gross.Tree.Kinetic.Motion y i z)
    (o : a ≤ b) (m : Icc a b ⊆ Icc (z first).1 (z last).1)
    (h : ∀ t ∈ Icc a b, y.E t (particlePosition z t) = 0) :
    ∀ t ∈ Icc a b, particleEnergy i z t = particleEnergy i z a := by
  intro t ht
  have e := p.work a t (m (left_mem_Icc.mpr o)).1 ht.1 (m ht).2
  apply sub_eq_zero.mp
  rw [e]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  simp [electricPower,h s ⟨hs.1.le,hs.2.trans ht.2⟩]

open Mollifier

theorem weighted_step (p : Gross.Tree.Kinetic.Motion y i z) (o : IsOpen A)
    (k : Bornology.IsBounded A) (m : Icc a b ⊆ Icc (z first).1 (z last).1 ∩ T)
    (u : a ≤ b) (l : particlePosition z a ∈ A) (r : particlePosition z b ∉ closure A)
    (h : ∀ t ∈ Icc a b, y.E t (particlePosition z t) = 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal (particleEnergy i z a) ≤
      accrued (weighted i (fraction δ A)) T z := by
  have c := constant_energy p u (m.trans inter_subset_left) h
  have w : z ∈ passages A (Icc a b) :=
    ⟨a,b,u,subset_inter (m.trans inter_subset_left) Subset.rfl,l,r⟩
  filter_upwards [test p o k w] with δ d
  have e := inter_eq_self_of_subset_right (m.trans inter_subset_left)
  rw [score,e] at d
  refine le_trans ?_ (lintegral_mono_set m
    (f:=fun t => weighted i (fraction δ A) (travel z t)))
  have f := mul_le_mul_right d (ENNReal.ofReal (particleEnergy i z a))
  rw [mul_one,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at f
  refine f.trans (setLIntegral_mono' measurableSet_Icc ?_)
  intro t ht
  change _ ≤ ENNReal.ofReal (particleEnergy i z t) * _
  rw [c t ht]

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
