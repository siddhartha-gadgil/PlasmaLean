/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteFlux

/-! # Finite energy masses and the magnetic pullback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

variable {B V U : Space → Space} {x : Space} {D : Set Space}
variable {p γ h K : ℝ}

variable {n : Space → ℝ}

structure Mass (D : Set Space) (γ : ℝ) (n : Space → ℝ) : Prop where
  pos : ∀ᵐ x ∂volume.restrict D, 0 ≤ n x
  mem : IntegrableOn n D
  power : IntegrableOn (fun x => (n x)^γ) D
  conserved : (∫ x in D, n x - 1) = 0

theorem side_int {f : Space → ℝ} (s : Side D B) (c : ContinuousOn f (closure D)) :
    IntegrableOn f D := (c.integrableOn_compact s.cp).mono_set subset_closure

theorem side_const (s : Side D B) (a : ℝ) : IntegrableOn (fun _ => a) D :=
  side_int s continuousOn_const

theorem unit_mass (s : Side D B) (γ : ℝ) : Mass D γ (fun _ => 1) :=
  ⟨ae_of_all _ (fun _ => zero_le_one),side_const s 1,side_const s _,by simp⟩

theorem mult_weight (s : Side D B) {f g : Space → ℝ}
    (c : ContinuousOn f (closure D)) (i : IntegrableOn g D) :
    IntegrableOn (fun x => f x * g x) D := by
  obtain ⟨A,a⟩ := s.cp.exists_bound_of_continuousOn c
  apply i.bdd_mul ((c.mono subset_closure).aestronglyMeasurable s.md) (c:=A)
  filter_upwards [ae_restrict_mem s.md] with x hx using a x (subset_closure hx)

theorem cj (cv : ContDiff ℝ 2 V) : Continuous (pathJac V 1) :=
  (pathJac_smooth cv).continuous.comp (continuous_const.prodMk continuous_id)

theorem heat_int (s : Side D B) (m : Mass D γ n) (cv : ContDiff ℝ 2 V)
    (j : ∀ x ∈ closure D, 0 < pathJac V 1 x) :
    IntegrableOn (fun x => pathJac V 1 x * (n x/pathJac V 1 x)^γ) D := by
  have c : ContinuousOn (fun x => pathJac V 1 x ^ (1-γ)) (closure D) :=
    (cj cv).continuousOn.rpow_const fun x hx => Or.inl (j x hx).ne'
  refine (mult_weight s c m.power).congr ?_
  filter_upwards [ae_restrict_mem s.md,m.pos] with x hx pn
  have a := j x (subset_closure hx)
  rw [Real.div_rpow pn a.le,Real.rpow_sub a,Real.rpow_one]
  ring

theorem field_mem (cv : ContDiff ℝ 2 V) (a : Size V h)
    (m : MemLp U 2 (volume.restrict D)) :
    MemLp (fun x => U x + fderiv ℝ V x (U x)) 2 (volume.restrict D) := by
  have e : AEStronglyMeasurable (fun x => fderiv ℝ V x (U x)) (volume.restrict D) :=
    (show Continuous (fun z : (Space →L[ℝ] Space) × Space => z.1 z.2) by fun_prop
      ).comp_aestronglyMeasurable ((cv.continuous_fderiv (by norm_num)).aestronglyMeasurable.prodMk
      m.aestronglyMeasurable)
  have f : MemLp (fun x => fderiv ℝ V x (U x)) 2 (volume.restrict D) :=
    (m.norm.const_smul h).mono' e
      (ae_of_all _ fun x => (fderiv ℝ V x).le_of_opNorm_le (a x).2 _)
  exact m.add f

theorem stored_int (s : Side D B) (m : Mass D γ n) (cv : ContDiff ℝ 2 V)
    (a : Size V h) (u : NullFlux D U) (j : ∀ x ∈ closure D, 0 < pathJac V 1 x) (p : ℝ) :
    IntegrableOn (stored V B U n p γ) D := by
  have c : ContinuousOn (fun x => (pathJac V 1 x)⁻¹) (closure D) :=
    (cj cv).continuousOn.inv₀ fun _ e => (j _ e).ne'
  have y := square_int (field_mem cv a ((side_mem s).add u.mem))
  have i := mult_weight s c y
  have t := (heat_int s m cv j).const_mul (2*p/(γ-1))
  refine (i.add t).congr ?_
  exact ae_of_all _ fun x => by simp only [Pi.add_apply,stored,div_eq_inv_mul]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
