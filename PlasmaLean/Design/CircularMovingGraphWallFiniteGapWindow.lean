/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapForm

/-! # Regularity on a compact time interval at a moving vacuum state -/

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

namespace Gap

open Material WallVacuum

variable {D W : Set Space} {B Y V X Z : Space → Space}
    {R : ℝ → Space ≃ₜ Space} {t s : ℝ} {x : Space} {I : Set ℝ}

variable {a b : Space} {L r m : ℝ}

def Positive (R : ℝ → Space ≃ₜ Space) (I : Set ℝ) (D : Set Space) :=
  ∀ s ∈ I, ∀ x ∈ closure D, 0 < J R s x

theorem interval (cp : IsCompact (closure D)) (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (pos : ∀ x ∈ closure D, 0 < J R t x) :
    ∃ I ∈ 𝓝 t, IsCompact I ∧ Convex ℝ I ∧ Positive R I D := by
  have g : IsOpen {p : ℝ × Space | 0 < J R p.1 p.2} :=
    isOpen_lt continuous_const (smooth_J c).continuous
  obtain ⟨A,B,o,_,i,l,e⟩ := generalized_tube_lemma (isCompact_singleton (x:=t)) cp g
    (by rintro ⟨s,x⟩ ⟨h,hx⟩; obtain rfl := mem_singleton_iff.mp h; exact pos _ hx)
  obtain ⟨r,d,u⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (i (mem_singleton t)))
  exact ⟨_,closedBall_mem_nhds _ d,isCompact_closedBall ..,convex_closedBall ..,
    fun s hs x hx => @e (s,x) ⟨u hs,l hx⟩⟩

theorem form_pos (j : 0 < J R t x) (e : a ∈ sphere (0:Space) 1) : 0 < form R t x a a := by
  let w := LinearMap.equivOfDetNeZero (F R t x).toLinearMap j.ne'
  have h : F R t x a ≠ 0 := by
    intro z
    have m : w a = w 0 := z.trans (map_zero w).symm
    have k := w.injective m
    simp [k] at e
  rw [form_diag]
  exact div_pos (pow_pos (norm_pos_iff.mpr h) 2) j

theorem form_cont (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) (A : Set Space) :
    ContinuousOn (fun z : (ℝ × Space) × Space => form R z.1.1 z.1.2 z.2 z.2)
      ((I ×ˢ closure D) ×ˢ A) := by
  have a := ((smooth_F c).continuous.comp (continuous_fst (Y:=Space))).clm_apply continuous_snd
  exact (a.inner a).continuousOn.div ((smooth_J c).continuous.comp continuous_fst).continuousOn
    (fun _ u => (p _ u.1.1 _ u.1.2).ne')

theorem rate_cont (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (p : Positive R I D) (A : Set (Space × Space)) :
    ContinuousOn (fun z : (ℝ × Space) × Space × Space => rate R z.1.1 z.1.2 z.2.1 z.2.2)
      ((I ×ˢ closure D) ×ˢ A) := by
  have f := (smooth_F c).continuous.comp (continuous_fst (Y:=Space × Space))
  have d := (continuous_Fdot c).comp (continuous_fst (Y:=Space × Space))
  have j := (smooth_J c).continuous.comp (continuous_fst (Y:=Space × Space))
  have k := (continuous_Jdot c).comp (continuous_fst (Y:=Space × Space))
  have a := f.clm_apply continuous_snd.fst
  have b := f.clm_apply continuous_snd.snd
  have g := d.clm_apply continuous_snd.fst
  have h := d.clm_apply continuous_snd.snd
  exact ((((a.inner h).add (g.inner b)).mul j).sub ((a.inner b).mul k)).continuousOn.div
    (j.pow 2).continuousOn (fun _ u => pow_ne_zero _ (p _ u.1.1 _ u.1.2).ne')

end Gap
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
