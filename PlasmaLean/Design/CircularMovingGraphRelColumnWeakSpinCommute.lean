/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSpinCovariance
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinRealized

/-! # Commuting the second angular derivative through the radial smoothing error -/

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

namespace WeakSpin

open Translate

variable {T a b : ℝ} {K : Set Y} {j : Fin 3}
    {F : ℝ → Y → ℝ} {G : ℝ × Y → ℝ} {x : Y}

/-- Only one weak derivative is needed to pass from an angular flux
error to the full angular equation error. The identity is local in phase,
and the time exception is allowed to depend on the convolution center. -/
theorem Rep.commute (u : Rep T K j F G) (l : ∀ t, LocallyIntegrable (F t) volume)
    (α : ℝ) (pa : 0 < a) (pb : 0 < b) (h : closedBall x (max a b) ⊆ K) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      rotation j (spinError (F t) (rectangle a b) (softRate α b) j) x =
        spinError (fun y => G (t,y)) (rectangle a b) (softRate α b) j x := by
  filter_upwards [u.slices,
    u.identity _ (spinProbe_smooth a b j x) ((spinProbe_support pa pb j x).trans h),
    u.identity _ (rateProbe_smooth α a b j x) ((rateProbe_support α pa pb j x).trans h)]
    with t ht e v
  have c := rectangle_smooth a b
  have s := rectangle_compact pa pb
  have g := ht.locallyIntegrable
  have w := softRate_bound α pb
  have p := weighted_local w (l t)
  have d := weighted_local w g
  have q : SpinFree (fun z => softRate α b z.2) := fun _ => softRate_radial _ _
  unfold spinError
  erw [spin_deriv (rotation_smooth (sweep_smooth p c s) j)
    (rotation_smooth (sweep_smooth (l t) c s) j)
    ((softRate_smooth _ _).comp contDiff_snd) q j x]
  rw [(twice_sweep p c s x j).2,(twice_sweep (l t) c s x j).2,
    rotation_sweep d c s,rotation_sweep g c s]
  simp only [spinProbe_rotation,rateProbe_rotation,mul_neg,neg_mul,integral_neg,neg_neg] at e v
  congr 1
  · simpa only [weightedPhase,rateProbe,spinProbe,mul_assoc,mul_left_comm,mul_comm]
      using v.symm
  congr 1
  simpa only [spinProbe,mul_comm] using e.symm

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
