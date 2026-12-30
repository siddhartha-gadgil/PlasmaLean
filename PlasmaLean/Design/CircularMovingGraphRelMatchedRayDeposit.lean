/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayAffine

/-! # Relocating a force into the support of a fixed bump -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


/-- Smooth loads with no restrictions on the moments. -/
structure Load (f : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {ψ : Space → ℝ} {f g : Space → Space}

theorem Balanced.load (h : Balanced f) : Load f := ⟨h.smooth,h.compact⟩
theorem Load.integrable (h : Load f) : Integrable f :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem Load.integrable_moment (h : Load f) (v : Space) :
    Integrable (fun y => ⟪f y,v⟫ • y) := by
  have k : Continuous (fun y => ⟪f y,v⟫) := h.smooth.continuous.inner continuous_const
  refine (k.smul continuous_id).integrable_of_hasCompactSupport ?_
  exact hasCompactSupport_of_vanish h.compact.isCompact fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]

theorem Load.sub (h : Load f) (k : Load g) : Load (fun x => f x - g x) :=
  ⟨h.smooth.sub k.smooth,h.compact.sub k.compact⟩

theorem Load.add (h : Load f) (k : Load g) : Load (fun x => f x + g x) :=
  ⟨h.smooth.add k.smooth,h.compact.add k.compact⟩

theorem Load.moment_sub (h : Load f) (k : Load g) (v : Space) :
    moment (fun x => f x - g x) v = moment f v - moment g v := by
  unfold moment
  simp only [inner_sub_left,sub_smul]
  exact integral_sub (h.integrable_moment v) (k.integrable_moment v)

theorem Load.moment_add (h : Load f) (k : Load g) (v : Space) :
    moment (fun x => f x + g x) v = moment f v + moment g v := by
  unfold moment
  simp only [inner_add_left,add_smul]
  exact integral_add (h.integrable_moment v) (k.integrable_moment v)

/-- The same scalar density as in the divergence equation, evaluated
at the initial point. -/
def move (ψ : Space → ℝ) (f : Space → Space) (b y : Space) :=
  (-scalar ψ y b) • f y

def deposit (ψ : Space → ℝ) (f : Space → Space) (b : Space) := ∫ y, move ψ f b y

theorem move_local (a : Anchor ψ) (h : Load f) :
    Localized (move ψ f) := by
  refine ⟨?_, ⟨_,h.compact.isCompact,?_⟩, ⟨_,a.compact.isCompact,?_⟩⟩
  · have l : ContDiff ℝ ∞ (fun p : Space × Space => p.2 - p.1) := contDiff_snd.sub contDiff_fst
    have G : ContDiff ℝ ∞ (fun p : Space × Space => f p.2) := h.smooth.comp contDiff_snd
    have B : ContDiff ℝ ∞ (fun p : Space × Space => fderiv ℝ ψ p.1) :=
      (a.smooth.fderiv_right (by simp)).comp contDiff_fst
    have P : ContDiff ℝ ∞ (fun p : Space × Space => ψ p.1) := a.smooth.comp contDiff_fst
    exact ((B.clm_apply l).sub (contDiff_const.mul P)).neg.smul G
  · intro b y hy
    simp [move,image_eq_zero_of_notMem_tsupport hy]
  · intro b y hb
    simp [move,off_scalar y hb]

theorem deposit_support (ψ : Space → ℝ) (f : Space → Space) :
    tsupport (deposit ψ f) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro b hb
  by_contra c
  exact hb (by simp [deposit,move,off_scalar _ c])

theorem deposit_load (a : Anchor ψ) (h : Load f) : Load (deposit ψ f) := by
  have e : deposit ψ f = fun b => mix (move ψ f) (0,b) :=
    funext fun b => (from_start _ b).symm
  refine ⟨?_,a.compact.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (deposit_support ψ f)⟩
  rw [e]
  exact (move_local a h).mix_smooth.comp (contDiff_const.prodMk contDiff_id)

variable {G : Space → Space → Space}

theorem Localized.product (d : Localized G) :
    Integrable (Function.uncurry G) (volume.prod volume) := by
  obtain ⟨L,c,off⟩ := d.ends
  obtain ⟨K,k,start⟩ := d.starts
  rw [← Measure.volume_eq_prod]
  refine d.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (k.prod c) fun p hp => ?_)
  by_cases a : p.1 ∈ K
  · exact off p.1 p.2 fun b => hp ⟨a,b⟩
  · exact start p.1 p.2 a

theorem Localized.column (d : Localized G) (b : Space) :
    Integrable (G b) := by
  obtain ⟨L,c,off⟩ := d.ends
  have s : Continuous (G b) :=
    d.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact s.integrable_of_hasCompactSupport (HasCompactSupport.intro c (off b))

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
