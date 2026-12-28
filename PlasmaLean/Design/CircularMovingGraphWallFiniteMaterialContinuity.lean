/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialPullback

/-! # Joint continuity on compact time neighborhoods of positive Jacobian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

/-- Positivity at a single time extends uniformly across the closed cell. -/
theorem positive_window (cp : IsCompact (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) :
    ∃ I : Set ℝ, IsCompact I ∧ I ∈ 𝓝 t ∧ ∀ s ∈ I, ∀ x ∈ closure D, 0 < J R s x := by
  have op : IsOpen {p : ℝ × Space | 0 < J R p.1 p.2} :=
    isOpen_lt continuous_const (smooth_J c).continuous
  have sub : ({t} : Set ℝ) ×ˢ closure D ⊆ {p : ℝ × Space | 0 < J R p.1 p.2} := by
    rintro ⟨s,x⟩ ⟨(h : s = t),hx⟩
    subst s
    exact j x hx
  obtain ⟨U,V,a,_,m,b,w⟩ := generalized_tube_lemma isCompact_singleton cp op sub
  obtain ⟨I,k,i,r⟩ := exists_compact_subset a (m (mem_singleton t))
  exact ⟨I,k,mem_interior_iff_mem_nhds.mp i,
    fun s hs x hx => w (show (s,x) ∈ U ×ˢ V from ⟨r hs,b hx⟩)⟩

theorem potential_cont (cb : ContinuousOn B (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (μ p γ : ℝ) :
    ContinuousOn (potentialAt B R μ p γ t) (closure D) := by
  have f : Continuous (F R t) :=
    (smooth_F c).continuous.comp (continuous_const.prodMk continuous_id)
  have k : Continuous (J R t) :=
    (smooth_J c).continuous.comp (continuous_const.prodMk continuous_id)
  have m := (f.continuousOn.clm_apply cb).norm
  exact ((m.pow 2).div k.continuousOn (fun x hx => (j x hx).ne')).add
    (continuousOn_const.mul
      (k.continuousOn.rpow_const (fun x hx => Or.inl (j x hx).ne')))

theorem power_cont {I : Set ℝ} (cb : ContinuousOn B (closure D))
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ s ∈ I, ∀ x ∈ closure D, 0 < J R s x) (μ p ρ γ : ℝ) :
    ContinuousOn (Function.uncurry (powerAt B R μ p ρ γ)) (I ×ˢ closure D) := by
  have b : ContinuousOn (fun z : ℝ × Space => B z.2) (I ×ˢ closure D) :=
    cb.comp continuous_snd.continuousOn (fun _ h => h.2)
  have m := (smooth_F c).continuous.continuousOn.clm_apply b
  have n := (continuous_Fdot c).continuousOn.clm_apply b
  have k : ContinuousOn (Function.uncurry (J R)) (I ×ˢ closure D) :=
    (smooth_J c).continuous.continuousOn
  have d : ContinuousOn (Function.uncurry (Jdot R)) (I ×ˢ closure D) :=
    (continuous_Jdot c).continuousOn
  have l (z : ℝ × Space) (hz : z ∈ I ×ˢ closure D) :
      Function.uncurry (J R) z ≠ 0 := (j _ hz.1 _ hz.2).ne'
  have a := (m.inner (𝕜 := ℝ) n).div k l
  have h := ((m.norm.pow 2).mul d).div ((continuousOn_const (c := (2:ℝ))).mul (k.pow 2))
    (fun z hz => mul_ne_zero two_ne_zero (pow_ne_zero _ (l z hz)))
  have e := (continuousOn_const (c := μ*p)).mul
    (k.rpow_const (p := -γ) (fun z hz => Or.inl (l z hz)))
  have f := (smooth_velocity c).continuous.inner (𝕜 := ℝ) (continuous_acceleration c)
  exact ((a.sub h).sub (e.mul d)).add (continuousOn_const.mul f.continuousOn)

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
