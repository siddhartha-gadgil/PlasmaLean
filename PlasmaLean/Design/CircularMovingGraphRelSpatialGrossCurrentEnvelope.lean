/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentGuard

/-! # A scalar potential compensating the chosen vector probe -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- An increasing potential after inclusion of the specified work.
Only the half-space with clock at least −1 is needed for smoothing. -/
def Compensates (f : Field) (g : ℝ × Space → ℝ) :=
  ∀ x y : ℝ × Space, -1 ≤ x.1 → Before x y → g x ≤ g y + work f x y

theorem envelope (c : IsCompact K) (ne : K.Nonempty)
    (endTime : ∀ z ∈ K, z.1 ≤ 10) (f : Field) (g : Test) {M : ℝ} (p : 0 ≤ M) :
    ∃ v : Test, Compensates f v ∧ (∀ x ∈ K, v x ≤ g x) ∧
      ∀ x, ∃ y ∈ K, v x = g y + fare f M x y := by
  let k (x y : ℝ × Space) := g y + fare f M x y
  have m : Continuous (Function.uncurry k) := by
    unfold Function.uncurry k fare charge cost work square weight Clock.defect
    fun_prop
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
    have l := fare_le f p b hx (endTime _ hz)
    rw [e]
    refine (u z hz).trans ?_
    unfold k
    unfold cost at l
    linarith only [l,square_pos f x y]
  · intro x hx
    obtain ⟨_,_,_,u⟩ := j x
    simpa only [k,fare,charge,cost_self,defect_zero.mpr (Clock.refl x),mul_zero,add_zero]
      using u x hx
  intro x
  obtain ⟨y,hy,h,_⟩ := j x
  exact ⟨y,hy,h⟩

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
