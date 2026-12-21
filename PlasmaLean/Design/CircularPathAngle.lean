/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJointConstruction

/-! # Continuous cylindrical coordinates for a path away from the vertical axis -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Kinetic.GCLittlejohn Contract Fields

theorem path_angle {γ : ℝ → Euclid3} (cγ : Continuous γ) (dom : ∀ t, γ t ∈ domain) :
    ∃ φ : ℝ → ℝ, ∃ u : ℝ → Plane, Continuous φ ∧ Continuous u ∧
      ∀ t, 0 < 1+(u t).1 ∧ γ t = position (φ t) (u t).1 (u t).2 ∧
        Metric.infDist (γ t) mirrorAxis = √((u t).1^2+(u t).2^2) := by
  let g : ℝ × ℝ → ℂ := fun p => ⟨γ p.1 0,γ p.1 1⟩
  have co (i : Fin 3) : Continuous (fun t => γ t i) :=
    (PiLp.continuous_apply _ _ i).comp cγ
  have cg : Continuous g := Complex.continuous_ofReal.comp ((co 0).comp continuous_fst) |>.add
    ((Complex.continuous_ofReal.comp ((co 1).comp continuous_fst)).mul continuous_const) |>.congr
      (fun p => Complex.re_add_im (g p))
  have ne (p) : g p ≠ 0 := by
    intro e
    have e₁ : γ p.1 0 = 0 := congrArg Complex.re e
    have e₂ : γ p.1 1 = 0 := congrArg Complex.im e
    have h : 0 < γ p.1 0 ^ 2 + γ p.1 1 ^ 2 := dom _
    simp [e₁,e₂] at h
  obtain ⟨A,ca,polar⟩ := Forms.exists_angle_lift cg ne
  let φ := fun t : ℝ => A (t,0)
  let u := fun t : ℝ => (‖g (t,0)‖-1,γ t 2)
  have lift : Continuous (fun t : ℝ => (t,(0:ℝ))) := by fun_prop
  refine ⟨φ,u,ca.comp lift,((cg.comp lift).norm.sub continuous_const).prodMk (co 2),?_⟩
  intro t
  have r : 1+(u t).1 = ‖g (t,0)‖ := by simp [u]
  have hp : 0 < 1+(u t).1 := r.symm ▸ norm_pos_iff.mpr (ne _)
  have e := polar (t,0)
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at e
  have eq : γ t = position (φ t) (u t).1 (u t).2 := by
    unfold position
    rw [r]
    ext i
    fin_cases i <;> simp [circle,coordVec,φ,u]
    · simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.re e
    · simpa [-Complex.ofReal_cos,-Complex.ofReal_sin] using congrArg Complex.im e
  exact ⟨hp,eq,by rw [eq,axis_distance _ _ hp]⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
