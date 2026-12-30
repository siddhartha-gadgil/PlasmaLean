/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicIdentify
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicRegular

/-! # Variation of constants on a single species -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


/-- A continuous time coefficient can be frozen along an L¹ trajectory. -/
def linear (A L : ℝ → Space → ℝ) (u : Space → ℝ) (t : ℝ) (x : Space) :=
  (u x + prim (fun s p => A s p * Real.exp (prim L s p)) t x) *
    Real.exp (-prim L t x)

variable {A L : ℝ → Space → ℝ} {u : Space → ℝ}

theorem weighted (ca : Regular A) (cl : Regular L) :
    Regular (fun s p => A s p * Real.exp (prim L s p)) :=
  ca.mul (Regular.of_smooth cl.smooth.exp)

theorem linear_smooth (ca : Regular A) (cl : Regular L) (cu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (Function.uncurry (linear A L u)) :=
  ((cu.comp contDiff_snd).add (weighted ca cl).smooth).mul cl.smooth.neg.exp

theorem linear_initial (A L : ℝ → Space → ℝ) (u : Space → ℝ) :
    linear A L u 0 = u := by
  funext x
  simp [linear,prim]

theorem linear_derivative (ca : Regular A) (cl : Regular L) (u : Space → ℝ) (t : ℝ)
    (x : Space) : HasDerivAt (fun r => linear A L u r x)
      (A t x - L t x * linear A L u t x) t := by
  have h := (((weighted ca cl).slope t x).const_add (u x)).mul (cl.slope t x).neg.exp
  convert h using 1
  · rfl
  simp only [linear,Pi.neg_apply]
  rw [Real.exp_neg]
  field_simp
  ring

def Invariant (F : ℝ → Space → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 10, ∀ x y : Space, ‖x‖ = ‖y‖ → F t x = F t y

theorem Invariant.prim {F : ℝ → Space → ℝ} (r : Invariant F) : Invariant (prim F) := by
  intro t ht x y h
  apply intervalIntegral.integral_congr
  exact fun s hs => r s (uIcc_subset_Icc ⟨le_rfl,ht.1.trans ht.2⟩ ht hs) x y h

theorem linear_invariant (a : Invariant A) (l : Invariant L)
    (r : ∀ x y, ‖x‖ = ‖y‖ → u x = u y) : Invariant (linear A L u) := by
  have v : Invariant (fun s p => A s p * Real.exp (prim L s p)) := by
    intro t ht x y h
    dsimp only
    rw [a t ht x y h,l.prim t ht x y h]
  intro t ht x y h
  unfold linear
  rw [r x y h,l.prim t ht x y h,v.prim t ht x y h]

variable {V W : ℝ → Cell} {i : Fin 6}

/-- L¹ identity at every time, including the two endpoints. -/
theorem linear_agrees (ca : Regular A) (cl : Regular L) (cu : ContDiff ℝ 1 u)
    (c : Continuous V) (d : ∀ t ∈ Ioo 0 10, HasDerivAt V (W t) t)
    (e : ∀ t ∈ Ioo 0 10, ∀ᵐ x, W t (i,x) = A t x - L t x * V t (i,x))
    (z : ∀ᵐ x, V 0 (i,x) = u x)
    (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ x, V t (i,x) = linear A L u t x := by
  suffices j : ⇑(slot i (V t)) =ᵐ[volume] linear A L u t from
    (slot_ae i (V t)).symm.trans j
  refine identify ca.joint cl.joint (linear_smooth ca cl cu).continuous
    (linear_derivative ca cl u) ((slot i).continuous.comp c)
    (G := fun r => slot i (W r)) (fun r h => (slot i).hasFDerivAt.comp_hasDerivAt r (d r h))
    ?_ ?_ t ht
  · intro r hr
    filter_upwards [e r hr,slot_ae i (W r),slot_ae i (V r)] with x j f g
    rw [Function.comp_apply,f,g,j]
  rw [linear_initial]
  exact (slot_ae i (V 0)).trans z

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
