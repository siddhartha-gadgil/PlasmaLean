/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyReal

/-! # Operator-norm regularity of the translated Neumann energy

Here `a` is the family of operators for the variational problem, and `b`
takes the surface variation to its load, represented in the Hilbert space.
Composition with bounded maps preserves regularity without estimates on
the derivatives of the translated test functions.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open scoped RealInnerProductSpace

variable {P H V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : WithTop ℕ∞} {a : P → V →L[ℝ] V} {b : P → H →L[ℝ] V}

def translatedForm (B : V →L[ℝ] V →L[ℝ] W) (a : P → V →L[ℝ] V)
    (b : P → H →L[ℝ] V) (t : P) : H →L[ℝ] H →L[ℝ] W :=
  ((B.precompR H).flip (b t)).comp ((a t).inverse.comp (b t))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem translatedForm_apply (B : V →L[ℝ] V →L[ℝ] W) (a : P → V →L[ℝ] V)
    (b : P → H →L[ℝ] V) (t : P) (x y : H) :
    translatedForm B a b t x y = B ((a t).inverse (b t x)) (b t y) := rfl

theorem translatedForm_smooth [CompleteSpace V] (B : V →L[ℝ] V →L[ℝ] W)
    (ca : ContDiffAt ℝ n a 0) (cb : ContDiffAt ℝ n b 0) (inv : (a 0).IsInvertible) :
    ContDiffAt ℝ n (translatedForm B a b) 0 := by
  have ci := (inv.contDiffAt_map_inverse (n := n)).comp 0 ca
  exact ((B.precompR H).flip.contDiff.contDiffAt.comp 0 cb).clm_comp (ci.clm_comp cb)

def translatedEnergy (a : P → V →L[ℝ] V) (b : P → H →L[ℝ] V) :=
  translatedForm (innerSL ℝ) a b

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem translatedEnergy_apply (a : P → V →L[ℝ] V) (b : P → H →L[ℝ] V)
    (t : P) (x y : H) :
    translatedEnergy a b t x y = ⟪(a t).inverse (b t x),b t y⟫ := rfl

theorem translatedEnergy_smooth [CompleteSpace V]
    (ca : ContDiffAt ℝ n a 0) (cb : ContDiffAt ℝ n b 0) (inv : (a 0).IsInvertible) :
    ContDiffAt ℝ n (translatedEnergy a b) 0 :=
  translatedForm_smooth (innerSL ℝ) ca cb inv

/-- Real bilinear energy regarded as a complex-valued form on real inputs. -/
def translatedEnergyComplex (a : P → V →L[ℝ] V) (b : P → H →L[ℝ] V) :=
  translatedForm ((ContinuousLinearMap.compL ℝ V ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)) a b

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem translatedEnergyComplex_apply (a : P → V →L[ℝ] V) (b : P → H →L[ℝ] V)
    (t : P) (x y : H) :
    translatedEnergyComplex a b t x y = (⟪(a t).inverse (b t x),b t y⟫ : ℂ) := rfl

theorem translatedEnergyComplex_smooth [CompleteSpace V]
    (ca : ContDiffAt ℝ n a 0) (cb : ContDiffAt ℝ n b 0) (inv : (a 0).IsInvertible) :
    ContDiffAt ℝ n (translatedEnergyComplex a b) 0 :=
  translatedForm_smooth _ ca cb inv

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
