/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallScaleForm

/-! # Stability against every compatible motion after dilation -/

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
    {K W U V D : Set Space} {l L μ p q C b : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H X Y : Space → Space} {f g : Label}
    {v : TraceVacuum l j A B G F}

/-- The surface mass uses the dilated reference area and physical height. -/
def heightMass (L : ℝ) (i : CurvedFace) (f : Label) := L^2 * weightedRow i f f

theorem heightMass_scale (L : ℝ) (i : CurvedFace) (f : Label) :
    heightMass L i (L • f) = L^4 * weightedRow i f f := by
  rw [heightMass,stretch_row]
  ring

def Controlled (v : TraceVacuum l j A B G F) (H : Space → Space)
    (i o : CurvedFace) (Ψ : Space ≃ₜ Space) (W : Set Space)
    (L μ p q C : ℝ) (f g : Label) (X Y : Space → Space) : Prop :=
  (∃! T, ScaledResponse v H W L g T) ∧
  ∀ T, ScaledResponse v H W L g T → ∀ γ : ℝ, 0 ≤ γ →
    let Q := scaledQuadratic v H i o Ψ W L f g X Y T μ γ p q
    let E := scaledMagnetic v W L X Y T
    let P := scaledCompression v L X Y γ p q
    0 ≤ Q ∧ μ⁻¹ * (E/2 + (heightMass L i f + heightMass L o g)/L) + P ≤ Q ∧
    i.loadHalf f + o.loadHalf g ≤ C/L*(2*μ*Q) ∧
    (Q = 0 → f = 0 ∧ g = 0 ∧ E = 0 ∧ P = 0)

theorem controlled_stretch (pl : 0 < L) (ow : IsOpen W) (cw : IsCompact (closure W))
    (st : WallStable v H i o Ψ W μ p q C) (m : PlasmaMotion i o Ψ f g X Y) :
    Controlled v H i o Ψ W L μ p q C (L • f) (L • g) (stretch L X) (stretch L Y) := by
  obtain ⟨⟨T,rt,_⟩,bound⟩ := st f g X Y m
  obtain ⟨S,ls,_,e,unique⟩ := least_scale pl (ow.measurableSet.diff v.dom.oo.measurableSet)
    (cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) rt
  refine ⟨⟨S,ls,unique⟩,?_⟩
  intro R rr γ hg
  rw [unique R rr]
  obtain ⟨pos,low,half,z⟩ := bound T rt γ hg
  dsimp only
  rw [quadratic_scale v pl e,magnetic_scale v pl e,compression_scale v pl,
    heightMass_scale,heightMass_scale,stretch_half,stretch_half]
  refine ⟨mul_nonneg (by positivity) pos,?_,?_,?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left low (pow_nonneg pl.le 3))
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left half (sq_nonneg L)).trans
      (le_of_eq ?_))
    · ring
    field_simp
  · intro h
    obtain ⟨a,d,r,t⟩ := z ((mul_eq_zero.mp h).resolve_left (by positivity))
    simp only [a,d,r,t,smul_zero,mul_zero,and_self]

/-- No restriction to dilations of a selected set of motions is needed.
Every physical motion of the enlarged device has a compatible inverse. -/
theorem wall_scaled (u : WallData v H μ p q b i o U V D W Ψ C) (pl : 0 < L)
    (m : ScaledMotion L i o Ψ f g X Y) :
    Controlled v H i o Ψ W L μ p q C f g X Y := by
  have h := controlled_stretch pl u.wall.op u.wall.cp u.stable (unscale_motion m)
  rwa [stretch_inverse pl,stretch_inverse pl,smul_inv_smul₀ pl.ne',smul_inv_smul₀ pl.ne'] at h

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
