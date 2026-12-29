/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfTail

/-! # Exact compactly supported extensions at the intrinsic half-order cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

variable {i : CurvedFace} {N Ω : Set Space} {σ : ℝ}
    {X : Map3} {Q : Space → Space} {u : Space → ℝ}

private theorem integ (c : ContDiff ℝ 2 u) (k : HasCompactSupport u) :
    Integrable (fun x => ‖_root_.gradient u x‖^2) volume := by
  have h : HasCompactSupport (fun x => ‖_root_.gradient u x‖^2) :=
    (compact_gradient k).comp_left (g := fun z : Space => ‖z‖^2) (by simp)
  exact ((gradient_test c).1.continuous.norm.pow 2).integrable_of_hasCompactSupport h

private theorem energy_add {v : Space → ℝ} (cu : ContDiff ℝ 2 u) (ku : HasCompactSupport u)
    (cv : ContDiff ℝ 2 v) (kv : HasCompactSupport v) :
    SmoothBoundary.dirichlet (u+v) ≤ 2 * (SmoothBoundary.dirichlet u + SmoothBoundary.dirichlet v) := by
  have iu := integ cu ku
  have iv := integ cv kv
  unfold SmoothBoundary.dirichlet
  rw [← integral_add iu iv,← integral_const_mul]
  apply integral_mono (integ (cu.add cv) (ku.add kv)) ((iu.add iv).const_mul _)
  intro x
  have e : _root_.gradient (u+v) x = _root_.gradient u x + _root_.gradient v x := by
    unfold _root_.gradient
    rw [fderiv_add (cu.differentiable (by norm_num) _) (cv.differentiable (by norm_num) _),map_add]
  change ‖_root_.gradient (u+v) x‖^2 ≤ 2*(‖_root_.gradient u x‖^2 + ‖_root_.gradient v x‖^2)
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖_root_.gradient u x‖ - ‖_root_.gradient v x‖)]

/-- Only C² regularity is required for the exact closed gradient test. -/
def Lift (i : CurvedFace) (N : Set Space) (C : ℝ) :=
  ∀ w : Label, ContDiff ℝ ∞ w → Periodic w →
    ∃ u : Space → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ tsupport u ⊆ N ∧
      u ∘ i.toTestFace.map = w ∧
      SmoothBoundary.dirichlet u ≤ C^2 * halfCost (loadCoeff w)

theorem Extension.lift {C : ℝ} (ex : Extension i N C) : Lift i N (3*C) := by
  intro w c p
  obtain ⟨S,cr,pr,b,m⟩ := HalfAudit.truncate c p
  have h : 0 ≤ halfCost (loadCoeff w) := tsum_nonneg fun k =>
    mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)
  obtain ⟨u,du,ku,su,tr,e⟩ := ex (modes S) (loadCoeff w) (fun _ => 1) 1
    contDiff_const ⟨fun _ _ => rfl,fun _ _ => rfl⟩ (fun _ _ => by simp)
  obtain ⟨v,dv,kv,sv,tr',e'⟩ := ex {0} (fun _ => 1) _ _ cr pr b
  refine ⟨u+v,du.add dv,ku.add kv,(tsupport_add u v).trans (union_subset su sv),?_,?_⟩
  · funext q
    change (u ∘ i.toTestFace.map) q + (v ∘ i.toTestFace.map) q = w q
    rw [tr,tr']
    have z : RealPoly {0} (fun _ => 1) q = 1 := by
      simp [RealPoly,facePoly,faceWave,Newton.wave,phaseK]
    rw [Pi.mul_apply,Pi.mul_apply,z,one_mul,mul_one,Pi.sub_apply]
    exact add_sub_cancel _ _
  refine (energy_add du ku dv kv).trans ?_
  simp only [Real.sq_sqrt h,modeMass,Finset.sum_singleton,Frequency.R,
    Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,abs_zero,add_zero,norm_one,one_pow,
    mul_one] at e'
  simp only [one_pow,mul_one] at e
  nlinarith only [e,e',mul_le_mul_of_nonneg_left m (sq_nonneg C),mul_nonneg (sq_nonneg C) h]

theorem lift (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N) :
    ∃ C, 0 < C ∧ Lift i N C := by
  obtain ⟨C,p,e⟩ := extension op sub
  exact ⟨3*C,by positivity,e.lift⟩

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
