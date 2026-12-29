/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchOrbitRigid

/-! # Second variation of compact maxima without measurable selectors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Envelope

variable {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    {D : Set E} {S : Set Z}
    {F G H : ℝ → Z → E → ℝ} {t s : ℝ} {x : E} {z : Z} {A B : Z → ℝ}



/-- Smooth time dependence is imposed on each candidate. The maximum
itself may have ties and need not be differentiable. -/
structure Family (D : Set E) (F G H : ℝ → Z → E → ℝ) : Prop where
  cp : IsCompact D
  ne : D.Nonempty
  f : Continuous (fun p : ℝ × Z × E => F p.1 p.2.1 p.2.2)
  g : Continuous (fun p : ℝ × Z × E => G p.1 p.2.1 p.2.2)
  h : Continuous (fun p : ℝ × Z × E => H p.1 p.2.1 p.2.2)
  d : ∀ t z x, HasDerivAt (fun s => F s z x) (G t z x) t
  e : ∀ t z x, HasDerivAt (fun s => G s z x) (H t z x) t
  pos : ∀ z, ∀ x ∈ D, 0 ≤ H 0 z x

def topValue (D : Set E) (F : ℝ → Z → E → ℝ) (t : ℝ) (z : Z) :=
  sSup (F t z '' D)

/-- Continuous minorant for the second derivative on maximizing
labels. Its zero set detects a maximizer with zero second derivative. -/
def floorValue (D : Set E) (F H : ℝ → Z → E → ℝ) (z : Z) :=
  sInf ((fun x => H 0 z x + (topValue D F 0 z - F 0 z x)) '' D)

variable (a : Family D F G H)
include a

theorem Family.slice (t : ℝ) : Continuous (Function.uncurry (F t)) :=
  a.f.comp (continuous_const.prodMk continuous_id)

theorem Family.probe (t : ℝ) (z : Z) : Continuous (F t z) :=
  (a.slice t).comp (continuous_const.prodMk continuous_id)

theorem Family.top (t : ℝ) : Continuous (topValue D F t) :=
  a.cp.continuous_sSup (a.slice t)

theorem Family.le (t : ℝ) (z : Z) (hx : x ∈ D) : F t z x ≤ topValue D F t z :=
  le_csSup (a.cp.bddAbove_image (a.probe t z).continuousOn) (mem_image_of_mem _ hx)

theorem Family.high (t : ℝ) (z : Z) : ∃ x ∈ D, F t z x = topValue D F t z := by
  obtain ⟨x,hx,k⟩ := a.cp.exists_isMaxOn a.ne (a.probe t z).continuousOn
  refine ⟨x,hx,IsGreatest.csSup_eq ⟨mem_image_of_mem _ hx,?_⟩ |>.symm⟩
  rintro _ ⟨y,hy,rfl⟩
  exact k hy

theorem Family.penalty :
    Continuous (fun p : Z × E => H 0 p.1 p.2 + (topValue D F 0 p.1 - F 0 p.1 p.2)) :=
  (a.h.comp (continuous_const.prodMk continuous_id)).add
    (((a.top 0).comp continuous_fst).sub (a.slice 0))

theorem Family.floor : Continuous (floorValue D F H) :=
  a.cp.continuous_sInf (f:=fun z x => H 0 z x + (topValue D F 0 z - F 0 z x)) a.penalty

theorem Family.low (z : Z) :
    ∃ x ∈ D, floorValue D F H z = H 0 z x + (topValue D F 0 z - F 0 z x) ∧
      ∀ y ∈ D, floorValue D F H z ≤ H 0 z y + (topValue D F 0 z - F 0 z y) := by
  let h := fun x => H 0 z x + (topValue D F 0 z - F 0 z x)
  have d : Continuous h := a.penalty.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,k⟩ := a.cp.exists_isMinOn a.ne d.continuousOn
  have e : floorValue D F H z = h x := by
    refine IsLeast.csInf_eq ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact k hy
  exact ⟨x,hx,e,fun _ hy => e.trans_le (k hy)⟩

theorem Family.nonneg (z : Z) : 0 ≤ floorValue D F H z := by
  obtain ⟨x,hx,e,_⟩ := a.low z
  exact e.symm ▸ add_nonneg (a.pos z x hx) (sub_nonneg.mpr (a.le 0 z hx))

theorem Family.attain (h : floorValue D F H z = 0) :
    ∃ x ∈ D, F 0 z x = topValue D F 0 z ∧ H 0 z x = 0 := by
  obtain ⟨x,hx,e,_⟩ := a.low z
  exact ⟨x,hx,by linarith only [e,h,a.pos z x hx,a.le 0 z hx],
    by linarith only [e,h,a.pos z x hx,a.le 0 z hx]⟩

end Envelope

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
