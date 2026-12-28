/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathMagnitude

/-! # Force and energy estimates for individual kinetic histories -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

variable {B : ℝ}

/-- The field controls both the instantaneous radial acceleration and the
instantaneous power. Their integrated bounds hold on all subintervals
simultaneously. The momentum estimate concerns the magnitude only. -/
structure Bounds (y : SI.System W) (i : Fin 4) (z : Book) (B : ℝ) : Prop where
  rates : ∀ᵐ t ∂volume.restrict (lived z),
    ‖radialRate y i z t‖ ≤ B ∧ ‖electricPower y i z t‖ ≤ Fusion.keV * B
  changes : ∀ r s, (z first).1 ≤ r → r ≤ s → s ≤ (z last).1 →
    |‖particleMomentum z s‖ - ‖particleMomentum z r‖| ≤ B * (s-r) ∧
    |particleEnergy i z s - particleEnergy i z r| ≤ Fusion.keV * B * (s-r)

theorem bounds_of_electric (m : Motion y i z) (v : Magnitude y i z)
    (h : ∀ᵐ t ∂volume.restrict (lived z), ‖pathElectric y i z t‖ ≤ B) : Bounds y i z B := by
  have d : ∀ᵐ t ∂volume.restrict (lived z),
      ‖radialRate y i z t‖ ≤ B ∧ ‖electricPower y i z t‖ ≤ Fusion.keV * B := by
    filter_upwards [h] with t k
    exact ⟨(radialRate_bound _ _ _ _).trans k,(electricPower_bound _ _ _ _).trans
      (mul_le_mul_of_nonneg_left k (by norm_num [Fusion.keV]))⟩
  refine ⟨d,?_⟩
  intro r s a b c
  have k : Ioc r s ⊆ lived z := Ioc_subset_Ioc a c
  have q : ∀ᵐ t ∂volume.restrict (Ioc r s),
      ‖radialRate y i z t‖ ≤ B ∧ ‖electricPower y i z t‖ ≤ Fusion.keV * B :=
    ae_mono (Measure.restrict_mono k (le_refl volume)) d
  have l : volume (Ioc r s) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have f := norm_setIntegral_le_of_norm_le_const_ae l (q.mono fun _ e => e.1)
  have g := norm_setIntegral_le_of_norm_le_const_ae l (q.mono fun _ e => e.2)
  rw [v.change _ _ a b c,m.work _ _ a b c]
  rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr b),Real.norm_eq_abs] at f g
  exact ⟨f,g⟩

/-- The kinetic ceiling controls the electric force at every spatial
point, hence gives a first version without additional assumptions. -/
theorem Ledger.caps (p : Ledger D y i univ P Q) :
    ∀ᵐ z ∂P, Magnitude y i z ∧ Bounds y i z (y.u i).M ∧
      ∀ t ∈ I, ‖particleForce y i z t‖ ≤ (y.u i).M := by
  filter_upwards [p.motion,p.magnitude,p.real_support] with z h e k
  exact ⟨e,bounds_of_electric h e (ae_of_all _ fun _ => electricForce_bound _ _ _ _),
    fun t v => lorentz_bound _ _ _ _ _ (k.1 t v).2.2⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
