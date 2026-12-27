/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitClass

/-! # Finitely many translated coefficient estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace Frequency

open BoundedContinuousFunction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set Space}


variable {L V : Set Space} {P : AmbientShift}
  {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {A : Space → ℝ → E} {B : Space → ℝ → F}

/-- A finite family of translated coefficient estimates. -/
structure ActiveField (L V : Set Space) (P : AmbientShift) (f : AmbientField E) : Prop where
  base : FiniteField L 14 f
  cost : ∀ k r : ℕ, k+r ≤ 19 → DyCost 18 k L (fun j x =>
    Δ_[dyStep j] ^[k] (fun t => f (P.move t x)) (r • dyStep j))
  away : ∀ k r : ℕ, k+r ≤ 19 → UniformStep k V (fun j x =>
    Δ_[dyStep j] ^[k] (fun t => f (P.move t x)) (r • dyStep j))

structure LimitedProfile (K : Set Space) (A : Space → ℝ → E) : Prop where
  cont : ∀ t, Continuous (fun z => A z t)
  reg : ∀ z ∈ K, ContDiffAt ℝ 14 (Function.uncurry A) (z,0)
  cost : ∀ k r : ℕ, k+r ≤ 19 → DyCost 18 k K
    (fun j x => Δ_[dyStep j] ^[k] (A x) (r • dyStep j))

theorem DyProfile.limit (a : DyProfile 14 18 K A) : LimitedProfile K A :=
  ⟨a.cont,fun x hx => by simpa using a.reg x hx,fun k r h => a.cost k (by omega) r⟩

theorem ActiveField.limit {f : AmbientField E} (a : ActiveField L V P f) :
    LimitedProfile L (fun x t => f (P.move t x)) :=
  ⟨fun t => f.continuous.comp (P.regular t).continuous,fun _ _ =>
    ((show ContDiff ℝ 14 (⇑f) from by simpa using a.base.smooth).comp
      ((P.smooth.of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst))).contDiffAt,a.cost⟩

theorem LimitedProfile.smooth (hK : IsCompact K) (c : ContDiff ℝ 19 (Function.uncurry A)) :
    LimitedProfile K A := by
  have ca (t : ℝ) : Continuous (fun x => A x t) :=
    c.continuous.comp (continuous_id.prodMk (continuous_const (y := t)))
  refine ⟨ca,fun _ _ => (c.of_le (by norm_num)).contDiffAt,fun k r h => ?_⟩
  exact UniformStep.cost hK (fun j => continuous_delta ca _ _ _)
    (uniform_delta hK ca (fun _ _ => (c.of_le
      (show (k : WithTop ℕ∞) ≤ 19 by exact_mod_cast (show k ≤ 19 by omega))).contDiffAt) r)

theorem LimitedProfile.low (hK : IsCompact K) (a : LimitedProfile K A)
    {k : ℕ} (hk : k ≤ 14) (r : ℕ) :
    UniformStep k K (fun j x => Δ_[dyStep j] ^[k] (A x) (r • dyStep j)) :=
  uniform_delta hK a.cont (fun x hx => (a.reg x hx).of_le (by exact_mod_cast hk)) r

theorem LimitedProfile.bilinear (hK : IsCompact K)
    (M : E →L[ℝ] F →L[ℝ] G) (a : LimitedProfile K A) (b : LimitedProfile K B) :
    LimitedProfile K (fun x t => M (A x t) (B x t)) := by
  refine ⟨fun t => (M.continuous.comp (a.cont t)).clm_apply (b.cont t),
    fun z hz => (M.contDiff.contDiffAt.comp _ (a.reg z hz)).clm_apply (b.reg z hz),
    fun k r hk => ?_⟩
  have H := DyCost.product (n := 18) (k := k) hK k M
    (fun j x t => A x (t+r • dyStep j)) (fun j x t => B x (t+r • dyStep j))
  simp only [fwdDiff_iter_comp_add,zero_add,← add_smul] at H
  have eq (x : Space) (z h : ℝ) :
      Δ_[h] ^[k] (fun t => M (A x (t+z)) (B x (t+z))) 0 =
      Δ_[h] ^[k] (fun t => M (A x t) (B x t)) z := by
    rw [fwdDiff_iter_comp_add (f := fun t => M (A x t) (B x t)),zero_add]
  simp_rw [eq] at H
  apply H
  intro i l e
  subst k
  apply DyCost.bilinear hK M (a.cost i r (by omega)) (b.cost l (i+r) (by omega))
  by_cases small : i ≤ 14
  · exact .inl (a.low hK small r)
  · exact .inr (b.low hK (by omega) _)
