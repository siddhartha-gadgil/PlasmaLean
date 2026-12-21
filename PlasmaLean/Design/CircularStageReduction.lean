/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAdvance
public import PlasmaLean.Design.CircularLowResidual

/-! # Scaled residual and the single-step criterion for magnetic axis stability -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ c : ℝ} {E : Plane → Plane} {k : ℕ} {Y : ℝ → Plane}

def rescaledDefect (τ s r c : ℝ) (E : Plane → Plane) (Y : ℝ → Plane) (t : ℝ) : Plane :=
  (τ*(Y t).2,0) + E (embed r Y t) - drift s (shift τ s r) Y t - c • up

theorem defect_eq_scaled (hs : s ≠ 0) (t : ℝ) :
    defect τ s (shift τ s r) c E (embed r Y) t = s^2 • rescaledDefect τ s r c E Y t := by
  ext <;> simp [rescaledDefect, defect, twistStep, embed, shift, drift, up] <;>
    field_simp <;> ring

theorem Stage.rescaled (st : Stage τ s r δ E k Y c) (hs : s ≠ 0) (t : ℝ) :
    ‖rescaledDefect τ s r c E Y t‖ ≤ 1/(k:ℝ)^64 := by
  have a := st.residual t
  rw [defect_eq_scaled hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)] at a
  exact le_of_mul_le_mul_left a (sq_pos_of_ne_zero hs)

end CircleEquation
open CircleEquation

theorem MagneticTwist.stable_of_step {p : Poly} {A B τ : ℝ}
    {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) (step : StepProblem τ) : g.StableAxis :=
  h.stable_of_circle hh hp hA hB ha hb hd ht step.circle

end PlasmaLean.Circular.Construction.Flow
