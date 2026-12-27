/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionGroup

/-! # Removing neutral directions from the linear wall evolution -/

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

variable {E R : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
    (J : R →L[ℝ] E)

/-- Twice the unshifted energy on the position and velocity phase space. -/
def phaseEnergy : QuadraticForm ℝ (R × E) :=
  let F := LinearMap.fst ℝ R E
  let G := LinearMap.snd ℝ R E
  let K := J.toLinearMap.comp F
  LinearMap.BilinMap.toQuadraticMap
    ((innerₗ E).compl₁₂ G G + ((innerₗ R).compl₁₂ F F - (innerₗ E).compl₁₂ K K))

omit [CompleteSpace E] [CompleteSpace R] in
theorem phaseEnergy_apply (z : R × E) :
    phaseEnergy J z = ‖z.2‖^2 + (‖z.1‖^2 - ‖J z.1‖^2) := by
  simp only [← real_inner_self_eq_norm_sq]
  rfl


def unshifted (b : ‖J‖ ≤ 1) : ShiftCompletion (0 : R × E →ₗ[ℝ] E) (phaseEnergy J) 0 :=
  shift_completion _ _ _ (by
    intro z
    simp only [LinearMap.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,add_zero,phaseEnergy_apply]
    exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
      ((J.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) b)) 2)))

variable (s : ShiftCompletion (0 : R × E →ₗ[ℝ] E) (phaseEnergy J) 0)

omit [CompleteSpace E] [CompleteSpace R] in
theorem unshifted_norm (z : R × E) :
    ‖s.i z‖^2 = ‖z.2‖^2 + (‖z.1‖^2 - ‖J z.1‖^2) := by
  rw [s.norm_sq,zero_mul,add_zero,phaseEnergy_apply]

omit [CompleteSpace E] [CompleteSpace R] in
theorem phase_bound (z : R × E) : ‖s.i z‖ ≤ 2*‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [unshifted_norm J]
  nlinarith [sq_nonneg ‖J z.1‖,pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2,
    pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2]

variable (r : WaveGroup J)

def descended (t : ℝ) : s.V →L[ℝ] s.V :=
  (s.i.comp (r.run t).toLinearMap).extendOfNorm s.i

theorem wave_energy (z : R × E) (t : ℝ) :
    ‖s.i (r.run t z)‖ = ‖s.i z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [unshifted_norm J,unshifted_norm J]
  exact ((r.solve z.1 z.2 (fun a => (r.run a z).1) (fun a => (r.run a z).2)).mpr
    (fun _ => rfl)).energy t

theorem descended_run (t : ℝ) (z : R × E) :
    descended J s r t (s.i z) = s.i (r.run t z) := by
  exact LinearMap.extendOfNorm_eq (f := s.i.comp (r.run t).toLinearMap)
    s.dense ⟨1,fun a => by rw [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      wave_energy J s r,one_mul]⟩ z


theorem descended_zero (x : s.V) : descended J s r 0 x = x := by
  refine s.dense.induction_on (p := fun y => descended J s r 0 y = y) x
    (isClosed_eq (descended J s r 0).continuous continuous_id) ?_
  intro z
  rw [descended_run,r.start]

theorem descended_law (a b : ℝ) (x : s.V) :
    descended J s r (a+b) x = descended J s r a (descended J s r b x) := by
  refine s.dense.induction_on (p := fun y => descended J s r (a+b) y =
    descended J s r a (descended J s r b y)) x
    (isClosed_eq (descended J s r (a+b)).continuous
      ((descended J s r a).continuous.comp (descended J s r b).continuous)) ?_
  intro z
  rw [descended_run,descended_run,descended_run,r.law]

theorem descended_norm (t : ℝ) (x : s.V) : ‖descended J s r t x‖ = ‖x‖ := by
  refine s.dense.induction_on (p := fun y => ‖descended J s r t y‖ = ‖y‖) x
    (isClosed_eq (descended J s r t).continuous.norm continuous_norm) ?_
  intro z
  rw [descended_run,wave_energy J s r]

def unitary (t : ℝ) : s.V ≃ₗᵢ[ℝ] s.V :=
  { (descended J s r t).toLinearMap with
    invFun := descended J s r (-t)
    left_inv := fun x => by
      change descended J s r (-t) (descended J s r t x) = x
      rw [← descended_law,neg_add_cancel,descended_zero]
    right_inv := fun x => by
      change descended J s r t (descended J s r (-t) x) = x
      rw [← descended_law,add_neg_cancel,descended_zero]
    norm_map' := descended_norm J s r t }

theorem unitary_continuous (x : s.V) : Continuous (fun t => unitary J s r t x) := by
  have c (z : R × E) : Continuous (fun t => unitary J s r t (s.i z)) := by
    change Continuous (fun t => descended J s r t (s.i z))
    simp_rw [descended_run]
    exact (s.i.mkContinuous 2 (phase_bound J s)).continuous.comp (r.continuous z)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε pe
  have p : 0 < ε/3 := by positivity
  obtain ⟨z,h⟩ := s.dense.exists_dist_lt x p
  obtain ⟨δ,pd,k⟩ := Metric.continuousAt_iff.mp (c z).continuousAt (ε/3) p
  refine ⟨δ,pd,?_⟩
  intro a ha
  refine lt_of_le_of_lt (dist_triangle4 _ (unitary J s r a (s.i z))
    (unitary J s r t (s.i z)) _) ?_
  rw [(unitary J s r a).isometry.dist_eq,(unitary J s r t).isometry.dist_eq,dist_comm _ x]
  linarith [k ha]

/-- The unshifted norm may have neutral relabelings. On its Hausdorff
completion the wave acts by a strongly continuous group of surjective
linear isometries. -/
theorem unitary_action :
    ∃ U : ℝ → s.V ≃ₗᵢ[ℝ] s.V,
    (∀ t z, U t (s.i z) = s.i (r.run t z)) ∧ (∀ x, U 0 x = x) ∧
    (∀ a b x, U (a+b) x = U a (U b x)) ∧ ∀ x, Continuous (fun t => U t x) :=
  ⟨unitary J s r,descended_run J s r,descended_zero J s r,
    descended_law J s r,unitary_continuous J s r⟩

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
