/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallStrainDensity

/-! # Linear physical strain maps at a conducting wall -/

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
namespace WallLinear
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

abbrev Heights := lp (fun _ : FaceMode => ℂ) 2

def areaSpeed (i : CurvedFace) : Label →ₗ[ℝ] Label where
  toFun h z := i.area z * h z * i.speed z
  map_add' h g := by funext z; simp [mul_add,add_mul]
  map_smul' r h := by funext z; simp; ring

theorem areaSpeed_cont (i : CurvedFace) {h : Label} (c : Continuous h) :
    Continuous (areaSpeed i h) := ((jac_cont i.toClockFace).mul c).mul i.an.continuous

def coefficients (i : CurvedFace) (f : Label) (k : FaceMode) : ℂ :=
  Real.sqrt (R k 0) • loadCoeff (areaSpeed i f) k

private theorem coeff_sum (i : CurvedFace) {f : Label} (cf : ContDiff ℝ 1 f) (pf : Periodic f)
    (S : Finset FaceMode) :
    ∑ k ∈ S, ‖coefficients i f k‖^2 ≤ 2 * i.loadHalf f := by
  have p (k : FaceMode) := zero_le_one.trans (Frequency.one_le k 0)
  simp only [coefficients,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (p _)]
  exact (i.loadFourier cf pf).1 S


def weightCoeff (w : CurvedFace) (L : Motion i o Ψ →ₗ[ℝ] Label)
    (c : ∀ a, ContDiff ℝ 1 (L a)) (k : FaceMode) : Motion i o Ψ →ₗ[ℝ] ℂ :=
  √(R k 0) • (LinearMap.proj (⟨k,Finset.mem_singleton_self k⟩ : ↥({k} : Finset FaceMode))).comp
    (traceMap {k} ((areaSpeed w).comp L) (fun a => areaSpeed_cont w (c a).continuous))

def heightMap (w : CurvedFace) (L : Motion i o Ψ →ₗ[ℝ] Label)
    (c : ∀ a, ContDiff ℝ 1 (L a)) (p : ∀ a, Periodic (L a)) :
    Motion i o Ψ →ₗ[ℝ] Heights where
  toFun a := ⟨coefficients w (L a),by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    exact summable_of_sum_le (fun k => sq_nonneg _) (coeff_sum w (c a) (p a))⟩
  map_add' a d := lp.ext (funext fun k => map_add (weightCoeff w L c k) a d)
  map_smul' r a := lp.ext (funext fun k => map_smul (weightCoeff w L c k) r a)

theorem height_bound (w : CurvedFace) (L : Motion i o Ψ →ₗ[ℝ] Label)
    (c : ∀ a, ContDiff ℝ 1 (L a)) (p : ∀ a, Periodic (L a)) (a : Motion i o Ψ) :
    ‖heightMap w L c p a‖^2 ≤ 2 * w.loadHalf (L a) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) (heightMap w L c p a)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  exact le_of_tendsto h (Eventually.of_forall (coeff_sum w (c a) (p a)))

def h₁ : Motion i o Ψ →ₗ[ℝ] Heights :=
  heightMap i height₁ (fun a => (labels a u.reg u.ref.oo).1)
    (fun a => (labels a u.reg u.ref.oo).2.1)

def h₂ : Motion i o Ψ →ₗ[ℝ] Heights :=
  heightMap o height₂ (fun a => (labels a u.reg u.ref.oo).2.2.1)
    (fun a => (labels a u.reg u.ref.oo).2.2.2)

theorem height_sum (pg : 0 < γ) (a : Motion i o Ψ) :
    ‖h₁ u a‖^2 + ‖h₂ u a‖^2 ≤ (4*C*μ)*action u γ a := by
  have h := ((u.stable _ _ _ _ (valid a)).2 _ (least u a) γ pg.le).2.2.1
  rw [action_eq]
  refine le_trans (add_le_add (height_bound i height₁
    (fun a => (labels a u.reg u.ref.oo).1) (fun a => (labels a u.reg u.ref.oo).2.1) a)
    (height_bound o height₂ (fun a => (labels a u.reg u.ref.oo).2.2.1)
      (fun a => (labels a u.reg u.ref.oo).2.2.2) a)) ?_
  rw [← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) ?_
  change 2 * (C * (2*μ*wallQuadratic v H i o Ψ W (first a) (last a) (X a) (Y a)
    (responseMap u a) μ γ p q)) ≤ _
  exact le_of_eq (by ring)


/-- Half-order Fourier traces of both normal heights in reference coordinates.
The Fourier coefficients are multiplied by the reference area and angular
speed before the half-derivative weight is applied. -/
structure Normal where
  h : s.V →L[ℝ] Heights
  g : s.V →L[ℝ] Heights
  first_eq : ∀ a, h (s.i a) = h₁ u a
  last_eq : ∀ a, g (s.i a) = h₂ u a
  bound : ∀ x, ‖h x‖^2 + ‖g x‖^2 ≤ (4*C*μ)*(‖x‖^2 - ‖s.j x‖^2)

theorem normal_exists (pm : 0 < μ) (pg : 0 < γ) : Nonempty (Normal u s) := by
  have pc := u.pos
  have aux (L : Motion i o Ψ →ₗ[ℝ] Heights)
      (b : ∀ a, ‖L a‖^2 ≤ 4*C*μ*action u γ a) :
      ∃ A : s.V →L[ℝ] Heights, ∀ a, A (s.i a) = L a := by
    refine ⟨L.extendOfNorm s.i,LinearMap.extendOfNorm_eq s.dense ⟨√(4*C*μ),?_⟩⟩
    intro a
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),s.norm_sq,one_mul]
    exact (b a).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (by positivity))
  obtain ⟨a,ea⟩ := aux (h₁ u) (fun x => (le_add_of_nonneg_right (sq_nonneg _)).trans
    (height_sum u pg x))
  obtain ⟨b,eb⟩ := aux (h₂ u) (fun x => (le_add_of_nonneg_left (sq_nonneg _)).trans
    (height_sum u pg x))
  refine ⟨a,b,ea,eb,?_⟩
  intro y
  refine s.dense.induction_on (p := fun x => ‖a x‖^2 + ‖b x‖^2 ≤
    (4*C*μ)*(‖x‖^2 - ‖s.j x‖^2)) y (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [ea,eb,s.norm_sq,s.lift,one_mul,add_sub_cancel_right]
  exact height_sum u pg x

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
