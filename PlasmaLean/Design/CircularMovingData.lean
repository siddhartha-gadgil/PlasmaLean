/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStepBounds

/-! # Regularity and periodicity of the moving frame data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r δ ε c : ℝ} {E : Plane → Plane} {k : ℕ} {Y W : ℝ → Plane}

theorem Stage.moving_data (st : Stage τ s r δ E k Y c) (hd : δ ≤ 1/2)
    (hr : r ∈ Icc 2 4) (sm : SmallError 300 ε 1 5 E) (hs : s ≠ 0)
    (dx : ∀ t, HasDerivAt (embed r Y) (W t) t) (cw : ContDiff ℝ 299 W)
    (pw : Function.Periodic W (2*π))
    (ck : ContDiff ℝ 299 (fun t => twistColumn τ (fderiv ℝ E (embed r Y t))))
    (pk : Function.Periodic (fun t => twistColumn τ (fderiv ℝ E (embed r Y t))) (2*π))
    (ha : ∀ x, 0 < multiplier τ s (shift τ s r) E (embed r Y) W x) :
    RegularPeriodic 9 (logFactor τ s (shift τ s r) E (embed r Y) W) ∧
    RegularPeriodic 6 (normalRhs τ s (shift τ s r) c E (embed r Y) W (fun _ => 1)) ∧
    RegularPeriodic 6 (angleRhs τ s (shift τ s r) c E (embed r Y) W) ∧
    RegularPeriodic 6 (shear τ (shift τ s r) E (embed r Y) W (fun _ => 1)) := by
  let Ω := shift τ s r
  let K := fun t => twistColumn τ (fderiv ℝ E (embed r Y t))
  let D := defect τ s Ω c E (embed r Y)
  obtain ⟨cr,pr⟩ := st.regular hd hr sm
  have eq : D = fun t => s^2 • rescaledDefect τ s r c E Y t :=
    funext (defect_eq_scaled hs)
  have cd : ContDiff ℝ 299 D := by
    rw [eq]
    have cr' : ContDiff ℝ 299 (rescaledDefect τ s r c E Y) := cr.of_le (by norm_num)
    exact (contDiff_const (c := s^2)).smul cr'
  have pd : Function.Periodic D (2*π) := by
    intro t
    rw [eq]
    exact congrArg (fun x : Plane => s^2 • x) (pr t)
  have cshift : ContDiff ℝ 299 (fun t => W (t+Ω)) :=
    cw.comp (contDiff_id.add (contDiff_const (c := Ω)))
  have pshift (t : ℝ) : W (t+2*π+Ω) = W (t+Ω) := by
    rw [add_right_comm,pw]
  have nz (t : ℝ) : (W (t+Ω)).1 ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (st.tangent_lower hd dx _))
  have cs : ContDiff ℝ 299 (fun t => slope (W (t+Ω))) :=
    cshift.snd.div cshift.fst nz
  have ca : ContDiff ℝ 299 (multiplier τ s Ω E (embed r Y) W) :=
    contDiff_const.add (contDiff_const.mul (ck.snd.sub (cs.mul ck.fst)))
  change Function.Periodic K (2*π) at pk
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact ((ca.log (fun t => (ha t).ne')).div_const (s^2)).of_le (by norm_num)
  · intro t
    change Real.log (normalFactor s (W (t+2*π+Ω)) (K (t+2*π))) / s^2 = _
    rw [pshift,pk]
    rfl
  · exact ((cd.snd.sub (cs.mul cd.fst)).div_const (s^2*1)).of_le (by norm_num)
  · intro t
    change ((D (t+2*π)).2 - slope (W (t+2*π+Ω))*(D (t+2*π)).1)/(s^2*1) = _
    rw [pshift,pd]
    rfl
  · exact (cd.fst.div ((contDiff_const (c := s^2)).mul cshift.fst)
      (fun t => mul_ne_zero (pow_ne_zero _ hs) (nz t))).of_le (by norm_num)
  · intro t
    change (D (t+2*π)).1/(s^2*(W (t+2*π+Ω)).1) = _
    rw [pshift,pd]
    rfl
  · exact ((ck.fst.mul (contDiff_const (c := (1:ℝ)))).div cshift.fst nz).of_le (by norm_num)
  · intro t
    change (K (t+2*π)).1*1/(W (t+2*π+Ω)).1 = _
    rw [pshift,pk]
    rfl

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
