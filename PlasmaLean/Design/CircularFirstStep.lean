/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCorrection
public import PlasmaLean.Design.CircularIteration
public import PlasmaLean.Design.CircularQuantitative

/-! # The first moving-frame correction for the actual magnetic return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r ε : ℝ} {E : Plane → Plane}

/-- The frame equations at the initial graph can be solved for every
sufficiently small perturbation, with no Fourier hypotheses. -/
theorem first_step (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (size : |s| ≤ 1) (sm : SmallError 10 ε 1 5 E) (he : ε ≤ 1/4) (te : ε < |τ|) :
    ∃ (ξ h : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous h ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic h (2*π) ∧
      FrameStep τ s (shift τ s r) 0 E (fun t => (t,r)) (fun _ => (1,0)) ξ h b := by
  obtain ⟨ha,bound,cl,pl,close⟩ := base_factors τ sm hf.1 size he
  obtain ⟨hn,hd,hk⟩ := base_data (τ := τ) sm hf.1 hs
  apply correct_frame hf ht hs size (fun _ => one_ne_zero) ha bound ⟨cl,pl⟩ hn hd hk
  intro t
  have e := abs_lt.mp ((close t).trans_lt te)
  rcases lt_or_gt_of_ne ht with neg|pos
  · rw [abs_of_neg neg] at e
    exact mul_pos_of_neg_of_neg neg (by linarith)
  · rw [abs_of_pos pos] at e
    exact mul_pos pos (by linarith)

end CircleEquation
open CircleEquation
variable {p : Poly} {A B τ : ℝ}

/-- A common chart on a fixed action strip. At every sufficiently small
nonzero scale a frequency and a periodic first correction exist. -/
theorem MagneticTwist.correctable {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (ht : τ ≠ 0) :
    ∃ (e : OpenPartialHomeomorph Plane Plane) (E : ℝ → Plane → Plane),
      (0:Plane) ∈ e.source ∧ e 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in 𝓝[≠] 0,
        SmallError 10 ε 1 5 (E s) ∧
        g.Represents e A B s 1 5 (twistStep τ s (E s)) ∧
        MeetsGraphs 1 5 (twistStep τ s (E s)) ∧
        ∃ r, GoodFrequency τ s r ∧ ∃ (ξ h : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous h ∧
          Function.Periodic ξ (2*π) ∧ Function.Periodic h (2*π) ∧
          FrameStep τ s (shift τ s r) 0 (E s) (fun t => (t,r)) (fun _ => (1,0)) ξ h b := by
  obtain ⟨e,E,src,h0,small⟩ := h.small_twist hh hp hA hB ha hb hd zero_lt_one 5
  refine ⟨e,E,src,h0,?_⟩
  intro ε he
  let a := min (1/4) (|τ|/2)
  have pa : 0 < a := by unfold a; positivity
  have size : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [small 10 ε he,small 10 a pa,good_frequency ht,
    size.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s sm sa freq sz hn
  obtain ⟨r,hr⟩ := freq
  exact ⟨sm.1,sm.2.1,sm.2.2,r,hr,first_step hr ht hn sz.le sa.1 (min_le_left _ _)
    ((min_le_right _ _).trans_lt (half_lt_self (abs_pos.mpr ht)))⟩

end PlasmaLean.Circular.Construction.Flow
