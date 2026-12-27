/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedPoint

/-! # A majorant without derivatives of the two-point increment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Absorption

structure Band (η P L : ℝ) (W : Y × Y → ℝ) : Prop where
  width : 0 < η
  bound : 0 ≤ L
  nonneg : ∀ x, 0 ≤ W x
  angle : ∀ x j, |pairedRotation j W x| ≤ W x*L*‖x.1.2‖^2
  low : ∀ x, W x ≠ 0 → 2*η < ‖x.1.2‖
  high : ∀ x, W x ≠ 0 → ‖x.1.2‖ ≤ P
  near : ∀ x, W x ≠ 0 → |‖x.2.2‖ - ‖x.1.2‖| ≤ η

variable {W : Y × Y → ℝ} {E : ℝ → Space} {η L α P B b : ℝ}

def coefficient (α b : ℝ) (x : Y) := softRate α b x.2

def expense (η α L B P : ℝ) (W : Y × Y → ℝ) (U : Y → ℝ) (C : Fin 3 → Y → ℝ)
    (x : Y × Y) :=
  197 * rotationEnergy α W U x + 3 * base α L B P * W x +
    error α L P * spinResidual η W C x

theorem Band.joint_bound (d : Band η P L W) (a : 0 < α)
    (p : 0 < b) (q : b ≤ η) (e : ∀ z, ‖E z‖ ≤ B)
    (U : Y → ℝ) (C : Fin 3 → Y → ℝ) (x : Y × Y) :
    joint η W (radius η) (coefficient α b) U E C x ≤
      coefficient α b x.1 * phi (radius η x.1) (increment η U x) * pairedAngular W x +
        expense η α L B P W U C x := by
  by_cases h : W x = 0
  · have l (j : Fin 3) : pairedRotation j W x = 0 :=
      abs_nonpos_iff.mp (by simpa only [h,zero_mul] using d.angle x j)
    simp [joint,pairedCost,spinCost,floorFlux,expense,rotationEnergy,spinResidual,h,l]
  have lo := d.low x h
  have near := d.near x h
  have u : η ≤ ‖x.1.2‖ := by linarith
  have v : η ≤ ‖x.2.2‖ := by linarith [(abs_le.mp near).1]
  exact point (R:=radius η) (ν:=coefficient α b) (radius_eq d.width u)
    a d.bound (e _) (d.high x h) (d.nonneg x) (d.angle x) d.width lo near
    (softRate_eq α p (q.trans u)) (softRate_eq α p (q.trans v)) U C

theorem angular_off {x : Y × Y} (h : x ∉ tsupport W) : pairedAngular W x = 0 := by
  have off (j : Fin 3) : pairedRotation j W =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds h] with y hy
    simp [pairedRotation,fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport W from hy)]
  simp [pairedAngular,pairedRotation,(off _).fderiv_eq]

theorem Band.change_core (d : Band η P L W) (α : ℝ)
    (p : 0 < b) (q : b ≤ η) (x : Y × Y) :
    coefficient α b x.1 * pairedAngular W x = coefficient α η x.1 * pairedAngular W x := by
  by_cases m : η ≤ ‖x.1.2‖
  · rw [coefficient,coefficient,softRate_eq α p (q.trans m),softRate_eq α d.width m]
  have h : IsClosed {z : Y × Y | η ≤ ‖z.1.2‖} :=
    isClosed_le continuous_const continuous_fst.snd.norm
  have g : tsupport W ⊆ {z : Y × Y | η ≤ ‖z.1.2‖} :=
    closure_minimal (fun z e => by
      change η ≤ ‖z.1.2‖
      linarith [d.low z e,d.width]) h
  rw [angular_off (fun j => m (g j)),mul_zero,mul_zero]

end Absorption

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
