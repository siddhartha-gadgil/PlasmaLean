/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadShift
public import PlasmaLean.Design.CircularMovingGraphMovedCostSmall
public import PlasmaLean.Design.CircularMovingGraphMovedFramePair

/-! # Transport of physical magnetic load tests through the displacement -/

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


namespace Load

open GraphMetric
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {D : Set Space} {Y : Space → Space}
  {i j : CurvedFace} {U V : Plane → Plane} {K M A B : Plane → Space}

theorem finite_distortion (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C := by
  have d := reg.smooth.continuous_fderiv (by norm_num)
  have v : Continuous (fun x => |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (ContinuousLinearMap.continuous_det.comp d).continuousAt.abs.mul
      ((((reg.invert x).contDiffAt_map_inverse (n := 1)).continuousAt.comp d.continuousAt).norm.pow 2)
  obtain ⟨C,b⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn v.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro x
  by_cases h : x ∈ closedBall (0 : Space) R
  · exact (le_abs_self _).trans ((b x h).trans (le_max_right _ _))
  have e : Ψ =ᶠ[𝓝 x] id := (fix.mono (compl_subset_compl.mpr ball_subset_closedBall)).eventuallyEq_of_mem
    (isClosed_closedBall.isOpen_compl.mem_nhds h)
  rw [e.fderiv_eq,fderiv_id]
  simp [show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id]

/-- Normal variation tested on one side. Squaring makes the convention
for the outward normal immaterial. The other interface is held out of the test. -/
def Side (K M A : Plane → Space) (h : Label) (D : Set Space) (Y : Space → Space) :=
  MemLp Y 2 (volume.restrict D) ∧
    ∀ u : Space → ℝ, ContDiff ℝ 2 u → HasCompactSupport u → (∀ q, u (M q) = 0) →
      (SmoothBoundary.cell (fun q => h q * fderiv ℝ u (K q) (faceJac K q • A q)))^2 =
        (∫ x in D, ⟪Y x, gradient u x⟫)^2

def energy (D : Set Space) (Y : Space → Space) := ∫ x in D, ‖Y x‖^2

theorem side_test (reg : RegularMove Ψ) (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    (ck : ContDiff ℝ 1 K) (fr : ∀ q, fderiv ℝ K q (U q) = faceJac K q • A q)
    {C : ℝ} (bound : ∀ x, |(fderiv ℝ Ψ x).det| * ‖(fderiv ℝ Ψ x).inverse‖^2 ≤ C)
    (md : MeasurableSet D) {h : Label} (side : Side K M A h (Ψ '' D) Y) :
    Test i j U h (C * energy (Ψ '' D) Y) := by
  intro u cu ku zero
  let v := u ∘ Ψ.symm
  have cv : ContDiff ℝ 2 v := cu.comp (reg.backward.of_le (by norm_num))
  have kv : HasCompactSupport v := ku.comp_homeomorph Ψ.symm
  have e : v ∘ K = u ∘ i.toTestFace.map := by
    funext q
    simp [v,← mi]
  have z : ∀ q, v (M q) = 0 := fun q => by simp [v,← mj,zero]
  have a (q) : fderiv ℝ (u ∘ i.toTestFace.map) q (U q) =
      fderiv ℝ v (K q) (faceJac K q • A q) := by
    rw [← e,fderiv_comp _ (cv.differentiable (by norm_num) _) (ck.differentiable one_ne_zero _),
      ContinuousLinearMap.comp_apply,fr]
  simp_rw [functional,a]
  rw [side.2 v cv kv z]
  exact reg.test_cost md bound side.1 (cu.of_le (by norm_num)) ku

theorem side_high (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    (ck : ContDiff ℝ 1 K) (fr : FluxFrame K A B) {J : Label} (cj : Continuous J) :
    ∃ (L : Finset FaceMode) (C : ℝ), 0 < C ∧
      ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ k ∈ S, k ∈ L → a k = 0) →
      ∀ {D E : Set Space} {X Y : Space → Space}, MeasurableSet D → MeasurableSet E →
      Side K M A h (Ψ '' D) X → Side K M B h (Ψ '' E) Y →
      modeMass S a ≤ C * ((energy (Ψ '' D) X + energy (Ψ '' E) Y)/2 + potential J h) := by
  obtain ⟨P,pp,b⟩ := finite_distortion reg fix
  obtain ⟨U,V,frame,one,two⟩ := fr
  obtain ⟨L,C,pc,go⟩ := load_high off frame
    (show Continuous (fun q => (2*P) * J q) from continuous_const.mul cj)
  refine ⟨L,C*(2*P),by positivity,?_⟩
  intro S a h eq z D E X Y md me sx sy
  have x := side_test reg mi mj ck one b md sx
  have y := side_test reg mi mj ck two b me sy
  have en (D : Set Space) (X : Space → Space) : 0 ≤ energy D X :=
    integral_nonneg fun _ => sq_nonneg _
  have mono {W : Plane → Plane} {u v : ℝ} (t : Test i j W h u) (le : u ≤ v) :
      Test i j W h v := fun f c k m => (t f c k m).trans
        (mul_le_mul_of_nonneg_right le (integral_nonneg fun _ => sq_nonneg _))
  have l := go S a h _ eq z (mul_nonneg pp.le (add_nonneg (en (Ψ '' D) X) (en (Ψ '' E) Y)))
    (mono x (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en _ _)) pp.le))
    (mono y (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (en _ _)) pp.le))
  have e : potential (fun q => 2*P * J q) h = (2*P)*potential J h := by
    unfold potential
    simp_rw [mul_assoc (2*P),integral_const_mul]
  rw [e] at l
  exact l.trans (le_of_eq (by ring))

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
