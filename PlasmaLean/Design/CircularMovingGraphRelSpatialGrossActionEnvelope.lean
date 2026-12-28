/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionPrice

/-! # Causal compensation by an envelope with the action fee -/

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

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


def Fee.fare (f : Fee) (M : ℝ) (x y : ℝ × Space) := f.charge x y + M * Clock.defect x y

theorem Fee.fare_le (f : Fee) {M : ℝ} (p : 0 ≤ M) (h : Before x y)
    (hx : -1 ≤ x.1) (hz : z.1 ≤ 10) : f.fare M x z ≤ f.cost x y + f.fare M y z := by
  unfold Fee.fare
  rw [← add_assoc]
  exact add_le_add (f.divide h hx hz) (mul_le_mul_of_nonneg_left (Current.gap h z) p)

theorem lowerEnvelope (c : IsCompact K) (ne : K.Nonempty)
    (endTime : ∀ z ∈ K, z.1 ≤ 10) (f : Fee) (g : Test) {M : ℝ} (p : 0 ≤ M) :
    ∃ v : Test, Compensated f v ∧ (∀ x ∈ K, v x ≤ g x) ∧
      ∀ x, ∃ y ∈ K, v x = g y + f.fare M x y := by
  let k (x y : ℝ × Space) := g y + f.fare M x y
  have m : Continuous (Function.uncurry k) := by
    exact (g.continuous.comp continuous_snd).add ((f.continuous_charge continuous_fst
      continuous_snd).add (continuous_const.mul (Current.continuous_defect continuous_fst continuous_snd)))
  let v : Test := ⟨fun x => sInf (k x '' K),c.continuous_sInf m⟩
  have j (x : ℝ × Space) : ∃ y ∈ K, v x = k x y ∧ ∀ z ∈ K, v x ≤ k x z := by
    have a : Continuous (k x) := m.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,hy,h⟩ := c.exists_isMinOn ne a.continuousOn
    have l : IsLeast (k x '' K) (k x y) :=
      ⟨mem_image_of_mem _ hy,by rintro _ ⟨_,hz,rfl⟩; exact h hz⟩
    exact ⟨y,hy,l.csInf_eq,fun _ hz => l.csInf_eq.le.trans (h hz)⟩
  refine ⟨v,?_,?_,?_⟩
  · intro x y hx b
    obtain ⟨_,_,_,u⟩ := j x
    obtain ⟨z,hz,e,_⟩ := j y
    have l := f.fare_le p b hx (endTime _ hz)
    rw [e]
    refine (u z hz).trans ?_
    unfold k
    unfold Fee.cost Current.cost at l
    unfold expense
    linarith only [l,square_pos f.field x y]
  · intro x hx
    obtain ⟨_,_,_,u⟩ := j x
    simpa only [k,Fee.fare,f.clear (defect_zero.mpr (Clock.refl x)),f.self,
      defect_zero.mpr (Clock.refl x),mul_zero,add_zero]
      using u x hx
  intro x
  obtain ⟨y,hy,h,_⟩ := j x
  exact ⟨y,hy,h⟩

end Gross.Action

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
