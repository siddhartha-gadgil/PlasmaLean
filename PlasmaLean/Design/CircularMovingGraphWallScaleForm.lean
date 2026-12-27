/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallScale

/-! # Ideal energy on a dilated fixed-wall configuration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Dilation


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {K W : Set Space} {l L μ γ p q : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H X Y : Space → Space} {f g : Label}

def stretch (L : ℝ) (X : Space → Space) := L • (X ∘ back L)

theorem stretch_curl (pl : 0 < L) (X B : Space → Space) :
    frozen (stretch L X) (B ∘ back L) = frozen X B ∘ back L := by
  have e : (fun x => cross (stretch L X x) ((B ∘ back L) x)) =
      L • (fun x => cross ((X ∘ back L) x) ((B ∘ back L) x)) := by
    funext x
    change crossBilinear (L • X (back L x)) _ = _
    rw [map_smul]
    rfl
  have z : frozen (stretch L X) (B ∘ back L) = L • frozen (X ∘ back L) (B ∘ back L) := by
    funext x
    rw [frozen,fieldCurl,e,fderiv_const_smul_field,Pi.smul_apply,Fields.CylAlgebra.curlOp_smul]
    rfl
  rw [z,curl,smul_inv_smul₀ pl.ne']

theorem stretch_div (pl : 0 < L) (X : Space → Space) (x : Space) :
    fieldDiv (stretch L X) x = fieldDiv X (back L x) := by
  have z : fieldDiv (stretch L X) x = L * fieldDiv (X ∘ back L) x := by
    rw [stretch,fieldDiv,fderiv_const_smul_field]
    simp [fieldDiv,divOp,Finset.mul_sum]
  rw [z,div,mul_inv_cancel_left₀ pl.ne']

theorem stretch_jump (L : ℝ) (J f : Label) :
    Load.potential (L • J) (L • f) = L^3 * Load.potential J f := by
  simp only [Load.potential,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem stretch_row (L : ℝ) (i : CurvedFace) (f : Label) :
    weightedRow i (L • f) (L • f) = L^2 * weightedRow i f f := by
  simp only [weightedRow,Pi.smul_apply,smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem stretch_half (L : ℝ) (i : CurvedFace) (f : Label) :
    i.loadHalf (L • f) = L^2 * i.loadHalf f := by
  have e (k : FaceMode) :
      i.coefficients (i.density (i.loadNormalSpeed (L • f))) k =
        (L : ℂ) * i.coefficients (i.density (i.loadNormalSpeed f)) k := by
    simp only [ClockFace.coefficients,ClockFace.weighted,CurvedFace.loadNormalSpeed,CurvedFace.density,
      faceMean,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    rw [mul_left_comm (L:ℂ)]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  simp only [loadHalf,halfCost,e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring


/-- Physical displacement constraints on the two dilated surfaces.
The direction of each unit normal is unchanged under positive scaling. -/
structure ScaledMotion (L : ℝ) (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (f g : Label) (X Y : Space → Space) : Prop where
  cx : ContDiff ℝ 1 X
  cy : ContDiff ℝ 1 Y
  first : ∀ q, ⟪X (L • movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q
  inner : ∀ q, ⟪Y (L • movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q
  outer : ∀ q, ⟪Y (L • movedPoint Ψ o q),movedNormal Ψ o q⟫ = g q

theorem stretch_cont (L : ℝ) (c : ContDiff ℝ 1 X) : ContDiff ℝ 1 (stretch L X) := by
  unfold stretch back
  exact contDiff_const.smul (c.comp (by fun_prop))

theorem stretch_motion (pl : 0 < L) (m : PlasmaMotion i o Ψ f g X Y) :
    ScaledMotion L i o Ψ (L • f) (L • g) (stretch L X) (stretch L Y) := by
  refine ⟨stretch_cont _ m.cx,stretch_cont _ m.cy,?_,?_,?_⟩ <;>
    simp [stretch,back,inv_smul_smul₀ pl.ne',real_inner_smul_left,m.first,m.inner,m.outer]

theorem unscale_motion (m : ScaledMotion L i o Ψ f g X Y) :
    PlasmaMotion i o Ψ (L⁻¹ • f) (L⁻¹ • g) (stretch L⁻¹ X) (stretch L⁻¹ Y) := by
  refine ⟨stretch_cont _ m.cx,stretch_cont _ m.cy,?_,?_,?_⟩ <;>
    simp [stretch,back,real_inner_smul_left,m.first,m.inner,m.outer]

theorem stretch_inverse (pl : 0 < L) (X : Space → Space) :
    stretch L (stretch L⁻¹ X) = X := by
  funext x
  simp [stretch,back,smul_inv_smul₀ pl.ne']

variable (v : TraceVacuum l j A B G F)

def scaledMagnetic (W : Set Space) (L : ℝ) (X Y T : Space → Space) :=
  Load.energy (back L ⁻¹' core v.R v.z) (frozen X (v.F ∘ back L)) +
  Load.energy (back L ⁻¹' (core v.S v.w \ core v.R v.z)) (frozen Y (v.G ∘ back L)) +
  Load.energy (back L ⁻¹' (W \ core v.S v.w)) T

def scaledCompression (L : ℝ) (X Y : Space → Space) (γ p q : ℝ) :=
  γ*p*(∫ x in back L ⁻¹' core v.R v.z, fieldDiv X x ^ 2) +
  γ*q*(∫ x in back L ⁻¹' (core v.S v.w \ core v.R v.z), fieldDiv Y x ^ 2)

/-- Twice the ideal energy, evaluated on physical fields in the enlarged device. -/
def scaledQuadratic (H : Space → Space) (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (W : Set Space) (L : ℝ) (f g : Label) (X Y T : Space → Space) (μ γ p q : ℝ) :=
  μ⁻¹ * (scaledMagnetic v W L X Y T +
    Load.potential (normalJump (L • torusMap v.R v.z) (movedNormal Ψ i)
      (v.F ∘ back L) (v.G ∘ back L)) f +
    Load.potential (normalJump (L • torusMap v.S v.w) (movedNormal Ψ o)
      (v.G ∘ back L) ((H+v.correction.Y) ∘ back L)) g) +
  scaledCompression v L X Y γ p q

def ScaledResponse (H : Space → Space) (W : Set Space) (L : ℝ) (g : Label)
    (T : ShellL2 (back L ⁻¹' (W \ core v.S v.w))) : Prop :=
  WallVacuum.Least (back L ⁻¹' (W \ core v.S v.w))
    (fun a => -facePair (L • torusMap v.S v.w) ((H+v.correction.Y) ∘ back L) g a) T


theorem magnetic_scale (pl : 0 < L) {T Z : Space → Space}
    (e : Load.energy (back L ⁻¹' (W \ core v.S v.w)) Z =
      L^3 * Load.energy (W \ core v.S v.w) T) :
    scaledMagnetic v W L (stretch L X) (stretch L Y) Z = L^3 * wallMagnetic v W X Y T := by
  rw [scaledMagnetic,stretch_curl pl,stretch_curl pl,e,mass pl v.dom.oi.measurableSet,
    mass pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet),wallMagnetic]
  ring

theorem compression_scale (pl : 0 < L) :
    scaledCompression v L (stretch L X) (stretch L Y) γ p q = L^3 * wallCompression v X Y γ p q := by
  simp only [scaledCompression,stretch_div pl,wallCompression]
  rw [pull_volume pl v.dom.oi.measurableSet (fun x => fieldDiv X x ^ 2),
    pull_volume pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) (fun x => fieldDiv Y x ^ 2)]
  ring

theorem quadratic_scale (pl : 0 < L) {T Z : Space → Space}
    (e : Load.energy (back L ⁻¹' (W \ core v.S v.w)) Z =
      L^3 * Load.energy (W \ core v.S v.w) T) :
    scaledQuadratic v H i o Ψ W L (L • f) (L • g) (stretch L X) (stretch L Y) Z μ γ p q =
      L^3 * wallQuadratic v H i o Ψ W f g X Y T μ γ p q := by
  have n (T N : Map3) (F G : Space → Space) :
      normalJump (L • T) N (F ∘ back L) (G ∘ back L) = L • normalJump T N F G :=
    normalJump_dilate pl T N F G
  rw [scaledQuadratic,magnetic_scale v pl e,compression_scale v pl,n,n,stretch_jump,
    stretch_jump,wallQuadratic]
  ring

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
