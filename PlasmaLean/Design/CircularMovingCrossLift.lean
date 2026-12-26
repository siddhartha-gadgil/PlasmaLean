/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFourierLift

/-! # Three scalar Dirichlet lifts of a weighted normal cross product -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Set Fields Real Forms CoilControl CoilControl.Newton CoilControl.SmoothBoundary PhaseData

variable (i j : CurvedFace)

/-- The constant is independent of the finite mode set and the polynomial. -/
def CrossLift (B : Space → Space) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
    (∀ q, facePoly S a q = (h q : ℂ)) →
    ∃ Z : Fin 3 → Space → ℝ, (∀ k, ContDiff ℝ 2 (Z k)) ∧
      (∀ k, HasCompactSupport (Z k)) ∧
      (∀ k q, Z k (j.toTestFace.map q) = 0) ∧
      (∀ k q, Z k (i.toTestFace.map q) = h q * cross (i.N q) (B (i.toTestFace.map q)) k) ∧
      ∑ k, dirichlet (Z k) ≤ C * modeMass S a

variable (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))

include off

/-- Only regularity on the face is needed to lift the three coordinates. -/
theorem cross_lift (B : Space → Space) (cb : ContDiff ℝ 2 (B ∘ i.toTestFace.map)) :
    i.CrossLift j B := by
  let r := fun (k : Fin 3) q => cross (i.N q) (B (i.toTestFace.map q)) k
  have cr (k) : ContDiff ℝ 2 (r k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
      ((crossBilinear.contDiff.comp i.normal_analytic.contDiff).clm_apply cb)
  have pr (k) : Periodic (r k) := by
    have e (t) (p : ∀ q, i.toTestFace.map (q+t) = i.toTestFace.map q) (q) :
        r k (q+t) = r k q := by simp only [r,i.per t p,p]
    constructor
    · intro x y
      simpa using e (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y)
    · intro x y
      simpa using e (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y)
  have cj : IsClosed (range j.toTestFace.map) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  choose C nn lift using fun k => i.fourier_lift cj off (cr k) (pr k)
  refine ⟨∑ k, C k,Finset.sum_nonneg fun k _ => nn k,?_⟩
  intro S a h eq
  have le : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z => by simpa using Complex.abs_re_le_norm z
  choose Z cZ kZ zZ eZ bZ using fun k => lift k S a Complex.reCLM le
  refine ⟨Z,cZ,kZ,fun k q => zZ k _ (mem_range_self q),?_,?_⟩
  · intro k q
    rw [eZ,eq,mul_comm]
    rfl
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => bZ k

/-- The inner field is the pushforward of the first analytic frame vector. -/
theorem cross_lift_X : i.CrossLift j i.X := by
  apply i.cross_lift j off
  have e : i.X ∘ i.toTestFace.map =
      fun q => fderiv ℝ i.toTestFace.map q (i.U q) := funext fun q => (i.components.1 q).symm
  rw [e]
  exact i.ak.fderiv.contDiff.clm_apply i.frame.choose_spec.choose_spec.1.contDiff

/-- The outer field is the pushforward of the second analytic frame vector. -/
theorem cross_lift_Y : i.CrossLift j i.Y := by
  apply i.cross_lift j off
  have e : i.Y ∘ i.toTestFace.map =
      fun q => fderiv ℝ i.toTestFace.map q (i.V q) := funext fun q => (i.components.2 q).symm
  rw [e]
  exact i.ak.fderiv.contDiff.clm_apply i.frame.choose_spec.choose_spec.2.1.contDiff

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
