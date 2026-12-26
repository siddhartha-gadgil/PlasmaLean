/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingControlCorrection
public import PlasmaLean.Design.CircularMovingPairingTest

/-! # A bilinear pressure pairing on two faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace



variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

open Newton

def facePairing (i : CurvedFace) (a : X₁ →ₗ[ℝ] Label) (r : AnglePoint → Y₁ →L[ℝ] ℝ)
    (ca : ∀ x, Continuous (a x)) (cr : ∀ y, Continuous (fun z => r z y)) :
    X₁ →ₗ[ℝ] Y₁ →ₗ[ℝ] ℝ := by
  have ig (x y) : Integrable (fun z => i.area z * a x z * r z y) cellMeasure :=
    cell_integrable (((jac_cont i.toClockFace).mul (ca x)).mul (cr y))
  apply LinearMap.mk₂ ℝ (fun x y => weightedRow i (a x) (fun z => r z y))
  · intro x x' y
    simp only [weightedRow,map_add,Pi.add_apply,mul_add,add_mul]
    exact integral_add (ig x y) (ig x' y)
  · intro c x y
    simp only [weightedRow,map_smul,Pi.smul_apply,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring
  · intro x y y'
    simp only [weightedRow,map_add,mul_add]
    exact integral_add (ig x y) (ig x y')
  · intro c x y
    simp only [weightedRow,map_smul,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    ring

variable (i o : CurvedFace) (a : X₁ →ₗ[ℝ] Label) (b : X₂ →ₗ[ℝ] Label)
    (r : AnglePoint → Y₁ →L[ℝ] ℝ) (s : AnglePoint → Y₂ →L[ℝ] ℝ)
    (ca : ∀ x, Continuous (a x)) (cb : ∀ x, Continuous (b x))
    (cr : ∀ y, Continuous (fun z => r z y)) (cs : ∀ y, Continuous (fun z => s z y))

def pairingProduct (l : ℝ) : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ :=
  l • ((facePairing i a r ca cr).compl₁₂ (LinearMap.fst ℝ X₁ X₂) (LinearMap.fst ℝ Y₁ Y₂) +
    (facePairing o b s cb cs).compl₁₂ (LinearMap.snd ℝ X₁ X₂) (LinearMap.snd ℝ Y₁ Y₂))

theorem pairingProduct_apply (l : ℝ) (x : X₁ × X₂) (y : Y₁ × Y₂) :
    pairingProduct i o a b r s ca cb cr cs l x y =
      l * (weightedRow i (a x.1) (fun z => r z y.1) + weightedRow o (b x.2) (fun z => s z y.2)) :=
  rfl

variable {l : ℝ}

theorem pairingProduct_injective (pl : 0 < l)
    (fa : ∀ x, (∀ y, weightedRow i (a x) (fun z => r z y) = 0) → x = 0)
    (fb : ∀ x, (∀ y, weightedRow o (b x) (fun z => s z y) = 0) → x = 0) :
    Function.Injective (pairingProduct i o a b r s ca cb cr cs l) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have e (y) := DFunLike.congr_fun hx y
  apply Prod.ext
  · apply fa
    intro y
    simpa [pairingProduct,pl.ne',facePairing,weightedRow] using e (y,0)
  · apply fb
    intro y
    simpa [pairingProduct,pl.ne',facePairing,weightedRow] using e (0,y)

theorem pairingProduct_separates (pl : 0 < l)
    (fr : ∀ y, (∀ x, weightedRow i (a x) (fun z => r z y) = 0) → y = 0)
    (fs : ∀ y, (∀ x, weightedRow o (b x) (fun z => s z y) = 0) → y = 0) :
    ∀ y, (∀ x, pairingProduct i o a b r s ca cb cr cs l x y = 0) → y = 0 := by
  intro y hy
  apply Prod.ext
  · apply fr
    intro x
    simpa [pairingProduct_apply,pl.ne',weightedRow] using hy (x,0)
  · apply fs
    intro x
    simpa [pairingProduct_apply,pl.ne',weightedRow] using hy (0,x)

open scoped ContDiff

/-- A face map covers the smooth periodic tests. The map itself can take values
of lower regularity. -/
def CoversTests {E : Type*} (f : E → Label) : Prop :=
  ∀ h : Label, ContDiff ℝ ∞ h → Periodic h → ∃ x, f x = h

include ca in
theorem facePairing_left (pa : ∀ x, Periodic (a x))
    (fa : ∀ x, a x = 0 → x = 0) (cover : CoversTests (fun y z => r z y)) :
    ∀ x, (∀ y, weightedRow i (a x) (fun z => r z y) = 0) → x = 0 := by
  intro x hx
  apply fa
  apply weightedRow_test i (ca x) (pa x)
  intro h ch ph
  obtain ⟨y,rfl⟩ := cover h ch ph
  rw [weightedRow_comm]
  exact hx y

include cr in
theorem facePairing_right (pr : ∀ y, Periodic (fun z => r z y))
    (fr : ∀ y, (∀ z, r z y = 0) → y = 0) (cover : CoversTests a) :
    ∀ y, (∀ x, weightedRow i (a x) (fun z => r z y) = 0) → y = 0 := by
  intro y hy
  apply fr
  have e := weightedRow_test i (cr y) (pr y) (by
    intro h ch ph
    obtain ⟨x,rfl⟩ := cover h ch ph
    exact hy x)
  exact fun z => congrFun e z

theorem pairingProduct_tests (pl : 0 < l)
    (pa : ∀ x, Periodic (a x)) (pb : ∀ x, Periodic (b x))
    (pr : ∀ y, Periodic (fun z => r z y)) (ps : ∀ y, Periodic (fun z => s z y))
    (fa : ∀ x, a x = 0 → x = 0) (fb : ∀ x, b x = 0 → x = 0)
    (fr : ∀ y, (∀ z, r z y = 0) → y = 0) (fs : ∀ y, (∀ z, s z y = 0) → y = 0)
    (ta : CoversTests a) (tb : CoversTests b)
    (tr : CoversTests (fun y z => r z y)) (ts : CoversTests (fun y z => s z y)) :
    let B := pairingProduct i o a b r s ca cb cr cs l
    (∀ y, (∀ x, B x y = 0) → y = 0) ∧ Function.Injective B :=
  ⟨pairingProduct_separates i o a b r s ca cb cr cs pl
      (facePairing_right i a r cr pr fr ta) (facePairing_right o b s cs ps fs tb),
    pairingProduct_injective i o a b r s ca cb cr cs pl
      (facePairing_left i a r ca pa fa tr) (facePairing_left o b s cb pb fb ts)⟩

end PlasmaLean.Circular.CoilControl.SmoothBoundary
