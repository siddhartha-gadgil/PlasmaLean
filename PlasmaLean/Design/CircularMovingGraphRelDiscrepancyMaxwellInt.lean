/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyCurl

/-! # Integrability of weak Maxwell tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}


abbrev tube (t : ℝ) (D : Set Space) := volume.restrict (sectionSet t D)

theorem section_bound {E : Type} [NormedAddCommGroup E] {u : Spacetime → E}
    (c : IsCompact D) (t : ℝ) (h : Continuous u) :
    ∃ M, ∀ᵐ x ∂tube t D, ‖u x‖ ≤ M := by
  obtain ⟨W,b,l⟩ := Comparison.section_box t c
  obtain ⟨M,m⟩ := b.exists_bound_of_continuousOn h.continuousOn
  exact ⟨M,(ae_restrict_mem (section_meas t c.measurableSet)).mono fun x d => m x (l d)⟩

theorem times {u v : Spacetime → ℝ} (c : IsCompact D) (h : Continuous u)
    (l : Integrable v (tube t D)) : Integrable (fun x => u x * v x) (tube t D) := by
  obtain ⟨M,m⟩ := section_bound c t h
  exact l.bdd_mul h.aestronglyMeasurable m

theorem apply_test (c : IsCompact D) (h : ContDiff ℝ ∞ φ)
    {u : Spacetime → ℝ × Space} (j : Integrable u (tube t D)) :
    Integrable (fun x => fderiv ℝ φ (x.fst,x.snd) (u x)) (tube t D) := by
  have d : Continuous (fun x : Spacetime => fderiv ℝ φ (x.fst,x.snd)) :=
    (h.continuous_fderiv (by simp)).comp (by fun_prop)
  obtain ⟨M,m⟩ := section_bound c t d
  have e : Continuous (fun x : Spacetime × (ℝ × Space) => fderiv ℝ φ (x.1.fst,x.1.snd) x.2) :=
    (d.comp continuous_fst).clm_apply continuous_snd
  refine (j.norm.const_mul M).mono'
    (e.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk j.aestronglyMeasurable)) ?_
  filter_upwards [m] with x b
  exact ((fderiv ℝ φ (x.fst,x.snd)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))

theorem response_int (c : IsCompact D) (h : ContDiff ℝ ∞ φ) (e : Space)
    (x : Integrable X (tube t D)) (y : Integrable Y (tube t D))
    (j : Integrable J (tube t D)) : Integrable (response X Y J e φ) (tube t D) := by
  have a : Integrable (fun x => cross e (Y x)) (tube t D) :=
    (crossBilinear e).integrable_comp y
  have b : Continuous (fun x : Spacetime => φ (x.fst,x.snd)) :=
    h.continuous.comp (by fun_prop)
  exact (apply_test c h ((x.inner_const (𝕜:=ℝ) e).prodMk a)).sub
    (times c b (j.inner_const (𝕜:=ℝ) e))

theorem gauss_int (c : IsCompact D) (h : ContDiff ℝ ∞ φ)
    (x : Integrable X (tube t D)) (r : Integrable ρ (tube t D)) :
    Integrable (gauss X ρ φ) (tube t D) := by
  have b : Continuous (fun x : Spacetime => φ (x.fst,x.snd)) :=
    h.continuous.comp (by fun_prop)
  exact (apply_test c h (integrable_zero Spacetime ℝ _ |>.prodMk x)).add (times c b r)

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
