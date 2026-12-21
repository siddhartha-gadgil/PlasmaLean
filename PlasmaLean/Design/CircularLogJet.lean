/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetProjection
public import PlasmaLean.Design.CircularJetFunctions
public import PlasmaLean.Design.CircularGaugeBounds
public import PlasmaLean.Design.CircularTangentJet

/-! # Uniform estimates for the logarithm in the moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


variable {τ s Ω d a : ℝ} {E : Plane → Plane} {X W : ℝ → Plane}

/-- The scaled logarithm is small when the normal tangent and
the action derivative of the perturbation are small. -/
theorem log_jet (τ : ℝ) (n l : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ {s Ω d a : ℝ} {E : Plane → Plane} {X W : ℝ → Plane},
      1 ≤ d → a ≤ 2 → |s| ≤ 1 → s ≠ 0 →
      Jet n l d 2 (fun t => (W (t+Ω)).1) →
      Jet n l d a (fun t => (W (t+Ω)).2) →
      Jet n l d a (fun t => (fderiv ℝ E (X t) up).1) →
      Jet n l d a (fun t => (fderiv ℝ E (X t) up).2) →
      (∀ t, |(W (t+Ω)).1-1| ≤ 1/2) →
      (∀ t, |(twistColumn τ (fderiv ℝ E (X t))).2 -
        slope (W (t+Ω))*(twistColumn τ (fderiv ℝ E (X t))).1| ≤ 1/4) →
      Jet n l d (H*a) (logFactor τ s Ω E X W) := by
  obtain ⟨I,hi,inv⟩ := Jet.inv_close n l 2
  let L := 1+2^n*(2^n*I)*(|τ|+2)
  have ip : 0 < I := by linarith
  have lp : 0 < L := by unfold L; positivity
  obtain ⟨Q,hq,ratio⟩ := Jet.ratio_close n l (L*2)
  have qp : 0 < Q := by linarith
  refine ⟨max 1 (2^n*L*Q),le_max_left _ _,?_⟩
  intro s Ω d a E X W hd ha hs hn w q u v hw hA
  have ap := q.nonneg
  let F := fun t => (twistColumn τ (fderiv ℝ E (X t))).2 -
    slope (W (t+Ω))*(twistColumn τ (fderiv ℝ E (X t))).1
  have jF : Jet n l d (L*a) F := by
    have p := q.div (inv hd w hw) hd
    have j := v.sub (p.mul ((u.weaken hd le_rfl ha).line hd τ) hd)
    unfold F slope twistColumn
    simp only [Prod.snd_add, Prod.fst_add, zero_add]
    apply j.weaken hd le_rfl
    apply le_of_eq
    unfold L
    ring
  have sz : |s^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hs
  have z := (jF.scale (s^2)).weaken hd le_rfl (show |s^2| * (L*a) ≤ L*2 by
    exact (mul_le_of_le_one_left (by positivity) sz).trans (by gcongr))
  have jr := ratio hd z (fun t => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) sz).trans (hA t))
  have eq : logFactor τ s Ω E X W = fun t => F t * logRatio (s^2*F t) :=
    funext fun t => scaled_log_eq _ _ hn
  rw [eq]
  apply (jF.mul jr hd).weaken hd le_rfl
  exact (le_of_eq (by ring : 2^n*(L*a)*Q = 2^n*L*Q*a)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ap)

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
