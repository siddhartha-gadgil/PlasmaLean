/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditTime

/-! # Unweighted angular heights of completed displacements -/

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

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

abbrev Surface := Lp ℝ 2 cellMeasure

theorem surface_mem {f : Label} (h : Continuous f) : MemLp f 2 cellMeasure :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    (cell_integrable (h.norm.pow 2))

def surface {f : Label} (h : Continuous f) : Surface := (surface_mem h).toLp f

theorem surface_pair {f g : Label} (h : Continuous f) (k : Continuous g) :
    ⟪surface h,surface k⟫ = ∫ z, f z * g z ∂cellMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(surface_mem h).coeFn_toLp,(surface_mem k).coeFn_toLp] with z hz kz
  change (surface h) z = _ at hz
  change (surface k) z = _ at kz
  rw [hz,kz,Real.inner_apply,mul_comm]

theorem surface_norm {f : Label} (h : Continuous f) :
    ‖surface h‖^2 = Load.potential 1 f := by
  rw [← real_inner_self_eq_norm_sq,surface_pair]
  simp only [Load.potential,Pi.one_apply,one_mul,sq]

def record (L : Motion i o Ψ →ₗ[ℝ] Label) (c : ∀ a, Continuous (L a)) :
    Motion i o Ψ →ₗ[ℝ] Surface where
  toFun a := surface (c a)
  map_add' a b := by
    unfold surface
    exact Eq.trans ((MemLp.toLp_eq_toLp_iff _ ((surface_mem (c a)).add
      (surface_mem (c b)))).mpr (Eventually.of_forall fun z =>
        congrFun (map_add L a b) z)) (MemLp.toLp_add _ _)
  map_smul' r a := by
    unfold surface
    exact Eq.trans ((MemLp.toLp_eq_toLp_iff _ ((surface_mem (c a)).const_smul r)).mpr
      (Eventually.of_forall fun z => congrFun (map_smul L r a) z)) (MemLp.toLp_const_smul _ _)

include u s

theorem extend_surface (m : 0 < μ) (g : 0 < γ) (w : CurvedFace)
    (L : Motion i o Ψ →ₗ[ℝ] Label) (c : ∀ a, ContDiff ℝ 1 (L a))
    (r : ∀ a, Periodic (L a))
    (l : ∀ a, w.loadHalf (L a) ≤ i.loadHalf (first a) + o.loadHalf (last a)) :
    ∃ H : s.V →L[ℝ] Surface, ∀ a, H (s.i a) = surface (c a).continuous := by
  let F := record L (fun a => (c a).continuous)
  obtain ⟨D,p,h⟩ := potential_bound w (continuous_const (y:=(1:ℝ)))
  have n := u.pos
  refine ⟨F.extendOfNorm s.i,LinearMap.extendOfNorm_eq s.dense ⟨√(D*(C*(2*μ))),?_⟩⟩
  intro a
  change ‖surface (c a).continuous‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),surface_norm]
  have e := ((u.stable _ _ _ _ (valid a)).2 _ (least u a) γ g.le).2.2.1
  have y : w.loadHalf (L a) ≤ C*(2*μ)*action u γ a := by
    rw [action_eq,mul_assoc C]
    exact (l a).trans e
  rw [s.norm_sq,one_mul,mul_assoc D]
  exact (le_abs_self _).trans ((h _ (c a) (r a)).trans
    (mul_le_mul_of_nonneg_left (y.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))) p))

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
