/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellSub

/-! # A spatial multiplier with vanishing interface errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

variable {X' Y' J' : Spacetime → Space} {ρ' : Spacetime → ℝ}
    {A' B' U' V' : Space → Space} {F' : Fin 6 → XP → ℝ} {χ : Space → ℝ}

def cutoff (χ : Space → ℝ) (φ : ℝ × Space → ℝ) (y : ℝ × Space) := χ y.2 * φ y

def cut {E : Type} [SMul ℝ E] (χ : Space → ℝ) (X : Spacetime → E) (x : Spacetime) :=
  χ x.snd • X x

def trim (χ : Space → ℝ) (A : Space → Space) (x : Space) := χ x • A x

def Outside (χ : Space → ℝ) (X : Spacetime → Space) (x : Spacetime) :=
  fderiv ℝ χ x.snd ≠ 0 → X x = 0

theorem cut_neg (χ : Space → ℝ) (X : Spacetime → Space) : cut χ (-X) = -cut χ X := by
  ext x
  simp [cut]

theorem Compact.cutoff (d : Compact t D φ) (h : ContDiff ℝ ∞ χ) :
    Compact t D (Maxwell.cutoff χ φ) := by
  refine ⟨(h.comp contDiff_snd).mul d.smooth,
    fun s l x u => notMem_tsupport_iff_eventuallyEq.mpr ?_⟩
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (d.support s l x u)] with y hy
  simp [Maxwell.cutoff,hy]

theorem cutoff_deriv (d : ContDiff ℝ ∞ φ) (h : ContDiff ℝ ∞ χ) (y : ℝ × Space)
    (a : ℝ) (v : Space) (hv : fderiv ℝ χ y.2 ≠ 0 → v = 0) :
    fderiv ℝ (cutoff χ φ) y (a,v) = fderiv ℝ φ y (χ y.2 • (a,v)) := by
  have s := (((h.differentiable (by simp)) _).hasFDerivAt.comp y
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt).mul
    ((d.differentiable (by simp) y).hasFDerivAt)
  have n : fderiv ℝ χ y.2 v = 0 := by
    by_cases hz : fderiv ℝ χ y.2 = 0
    · rw [hz]
      rfl
    rw [hv hz,map_zero]
  rw [show fderiv ℝ (cutoff χ φ) y = _ from s.fderiv,map_smul]
  simp [n]

theorem cutoff_response (d : ContDiff ℝ ∞ φ) (h : ContDiff ℝ ∞ χ)
    (e : Space) (x : Spacetime) (hx : Outside χ Y x) :
    response X Y J e (cutoff χ φ) x = response (cut χ X) (cut χ Y) (cut χ J) e φ x := by
  have sx (a : ℝ) (v : Space) : cross e (a • v) = a • cross e v :=
    map_smul (crossBilinear e) _ _
  have z : cross e 0 = 0 := map_zero (crossBilinear e)
  rw [response,response,cutoff_deriv d h _ _ _ (fun n => by rw [hx n,z])]
  simp only [cut,cutoff,real_inner_smul_left,sx]
  rw [show ∀ b a : ℝ, ∀ v : Space, b • (a,v) = (b*a,b • v) from fun _ _ _ => rfl]
  ring

theorem cutoff_gauss (d : ContDiff ℝ ∞ φ) (h : ContDiff ℝ ∞ χ)
    (x : Spacetime) (hx : Outside χ X x) :
    gauss X ρ (cutoff χ φ) x = gauss (cut χ X) (cut χ ρ) φ x := by
  rw [gauss,gauss,cutoff_deriv d h (x.fst,x.snd) 0 (X x) hx]
  simp only [cut,cutoff,smul_eq_mul]
  rw [show ∀ b : ℝ, ∀ v : Space, b • ((0:ℝ),v) = (0,b • v) from
    fun b v => by simp]
  ring

theorem face_trim (χ : Space → ℝ) (A : Space → Space) (e : Space)
    (φ : ℝ × Space → ℝ) (s : ℝ) : face (trim χ A) e φ s = face A e (cutoff χ φ) s := by
  unfold face
  apply integral_congr_ae
  filter_upwards with x
  rw [trim,real_inner_smul_left,cutoff]
  ring

theorem Evolution.cutoff (w : Evolution t D X Y J A U) (h : ContDiff ℝ ∞ χ)
    (a : ∀ᵐ x ∂tube t D, Outside χ Y x) :
    Evolution t D (cut χ X) (cut χ Y) (cut χ J) (trim χ A) (trim χ U) := by
  intro φ d e
  rw [face_trim,face_trim,w _ (d.cutoff h)]
  exact integral_congr_ae (a.mono fun x b => cutoff_response d.smooth h _ x b)

theorem Gauss.cutoff (w : Gauss t D X ρ) (h : ContDiff ℝ ∞ χ)
    (a : ∀ᵐ x ∂tube t D, Outside χ X x) :
    Gauss t D (cut χ X) (cut χ ρ) := by
  intro φ d
  rw [← w _ (d.cutoff h)]
  exact integral_congr_ae (a.mono fun x b => (cutoff_gauss d.smooth h x b).symm)

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
