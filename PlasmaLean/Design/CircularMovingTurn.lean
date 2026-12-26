/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMixedEnergy
public import PlasmaLean.Design.CircularMovingHalfDecay
public import PlasmaLean.Design.CircularResidualBounds

/-! # Resolving real translation orbits into two characters -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Frequency


/-- Work of two signed real modes after translation in one angle. -/
def turn (p q a b c d t : ℝ) : ℝ :=
  Real.cos (p*t) * (Real.cos (q*t) * a - Real.sin (q*t) * b) -
  Real.sin (p*t) * (Real.cos (q*t) * c - Real.sin (q*t) * d)

/-- Pair real and imaginary parts so that simultaneous rotations act by a character. -/
def character (a b c d : ℝ) : ℂ := ⟨a+d,c-b⟩

theorem character_turn (p q a b c d : ℝ) :
    (fun t => character (turn p q a b c d t) (turn p (-q) b a d c t)
      (turn (-p) q c d a b t) (turn (-p) (-q) d c b a t)) =
      translate (p-q) (character a b c d) := by
  funext t
  have e : Complex.I * ((p-q : ℝ) : ℂ) * t = ↑((p*t-q*t : ℝ)) * Complex.I := by
    push_cast
    ring
  unfold translate
  rw [e,Complex.exp_ofReal_mul_I]
  apply Complex.ext <;>
    simp only [turn,character,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,neg_mul,
      Real.cos_sub,Real.sin_sub,Real.cos_neg,Real.sin_neg] <;> ring

theorem character_recombine (a b c d : ℝ) :
    (character a b c d).re + (character a (-b) c (-d)).re = 2*a := by
  simp [character]
  ring

private theorem turn_reg (n : ℕ) (p q a b c d : ℝ) :
    ContDiff ℝ n (turn p q a b c d) := by
  unfold turn
  fun_prop

theorem char_bound {a b c d M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) (hd : |d| ≤ M) : ‖character a b c d‖ ≤ 4*M := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |a+d| + |c-b| ≤ _
  linarith [abs_add_le a d,abs_sub c b]

theorem turn_deriv {p q a b c d M : ℝ} {n : ℕ}
    (ha : |iteratedDeriv n (turn p q a b c d) 0| ≤ M)
    (hb : |iteratedDeriv n (turn p (-q) b a d c) 0| ≤ M)
    (hc : |iteratedDeriv n (turn (-p) q c d a b) 0| ≤ M)
    (hd : |iteratedDeriv n (turn (-p) (-q) d c b a) 0| ≤ M) :
    ‖iteratedDeriv n (translate (p-q) (character a b c d)) 0‖ ≤ 4*M := by
  let f := translate (p-q) (character a b c d)
  have cf : ContDiff ℝ n f := by
    have h : ContDiff ℝ n (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    unfold f translate
    fun_prop
  have r : Complex.reCLM ∘ f = turn p q a b c d + turn (-p) (-q) d c b a := by
    unfold f
    rw [← character_turn]
    rfl
  have i : Complex.imCLM ∘ f = turn (-p) q c d a b - turn p (-q) b a d c := by
    unfold f
    rw [← character_turn]
    rfl
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(Complex.reCLM ∘ iteratedDeriv n f) 0| + |(Complex.imCLM ∘ iteratedDeriv n f) 0| ≤ _
  rw [← iterated_linear _ n cf,← iterated_linear _ n cf,r,i,
    iteratedDeriv_add (turn_reg n _ _ _ _ _ _).contDiffAt (turn_reg n _ _ _ _ _ _).contDiffAt,
    iteratedDeriv_sub (turn_reg n _ _ _ _ _ _).contDiffAt (turn_reg n _ _ _ _ _ _).contDiffAt]
  exact (add_le_add (abs_add_le _ _) (abs_sub _ _)).trans (by linarith)

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
