/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidSlice

/-! # Small azimuthal shifts are small in the Lipschitz norm on each meridian -/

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
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- Planar displacement of a labelled point after a shift of the azimuth. -/
def step (R z : ℝ → ℝ → ℝ) (t s a : ℝ) : ℂ :=
  sectionAt R z (a,t+s) - sectionAt R z (a,t)

/-- On a sufficiently small neighbourhood the chord is approximated by a
single multiple of the angular tangent, uniformly over both angles. -/
theorem chord (e : EmbeddedTorus R z) (p : Plane) :
    ∃ U ∈ 𝓝 p, ∃ L : Plane →L[ℝ] ℂ, ∀ a b t : ℝ, (a,t) ∈ U → (b,t) ∈ U →
      ‖sectionAt R z (a,t) - sectionAt R z (b,t) - L (a-b,0)‖ ≤
        ‖L (a-b,0)‖ / 10 := by
  let L := fderiv ℝ (sectionAt R z) p
  have h : 0 < ‖L (1,0)‖ := norm_pos_iff.mpr (regular e p)
  let c : NNReal := ⟨‖L (1,0)‖/10, by positivity⟩
  have dc : 0 < c := show (0 : ℝ) < ‖L (1,0)‖/10 by positivity
  have sm := section_smooth e
  have d := sm.contDiffAt.hasStrictFDerivAt
    (sm.differentiable (by norm_num) p).hasFDerivAt (by norm_num)
  obtain ⟨U,hU,ap⟩ := d.approximates_deriv_on_nhds (.inr dc)
  refine ⟨U,hU,L,fun a b t x y => ?_⟩
  have q := ap _ x _ y
  rw [show ((a,t) - (b,t) : Plane) = (a-b,0) by ext <;> simp] at q
  refine q.trans_eq ?_
  have m : L (a-b,0) = (a-b) • L (1,0) := by
    rw [← map_smul]
    congr 1
    ext <;> simp
  rw [m,norm_smul,Prod.norm_def]
  rw [show (c:ℝ) = ‖L (1,0)‖/10 from rfl]
  simp
  ring

/-- Displacement control for four points using two relative chord bounds. -/
private theorem chords {u v l : ℂ} (a : ‖u-l‖ ≤ ‖l‖/10) (b : ‖v-l‖ ≤ ‖l‖/10) :
    ‖u-v‖ ≤ ‖v‖/4 := by
  have d : ‖u-v‖ ≤ ‖u-l‖ + ‖v-l‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (u-l) (v-l)
  have r : ‖l‖ ≤ ‖v‖ + ‖v-l‖ := by
    simpa using norm_sub_le v (v-l)
  linarith only [a,b,d,r,norm_nonneg l]

/-- A neighbourhood in the two labels, the azimuth and its displacement,
including the case where the labels differ by a whole number of turns. -/
theorem local_step (e : EmbeddedTorus R z) (a b t : ℝ) :
    ∀ᶠ p : (Plane × ℝ) × ℝ in 𝓝 (((a,b),t),0),
      ‖step R z p.1.2 p.2 p.1.1.1 - step R z p.1.2 p.2 p.1.1.2‖ ≤
        ‖sectionAt R z (p.1.1.1,p.1.2) - sectionAt R z (p.1.1.2,p.1.2)‖/4 := by
  by_cases he : sectionAt R z (a,t) = sectionAt R z (b,t)
  · obtain ⟨k,rfl⟩ := short_eq e he
    obtain ⟨U,hU,L,hL⟩ := chord e (a,t)
    let d := (k:ℝ)*(2*π)
    let p₀ : (Plane × ℝ) × ℝ := (((a,a+d),t),0)
    have ii (f : (Plane × ℝ) × ℝ → Plane) (c : Continuous f) (m : f p₀ = (a,t)) :
        ∀ᶠ p in 𝓝 p₀, f p ∈ U := c.continuousAt (m.symm ▸ hU)
    filter_upwards [ii (fun p => (p.1.1.1,p.1.2)) (by fun_prop) rfl,
      ii (fun p => (p.1.1.2-d,p.1.2)) (by fun_prop) (by simp [p₀]),
      ii (fun p => (p.1.1.1,p.1.2+p.2)) (by fun_prop) (by simp [p₀]),
      ii (fun p => (p.1.1.2-d,p.1.2+p.2)) (by fun_prop) (by simp [p₀])] with p h g h' g'
    have m := chords (hL _ _ _ h' g') (hL _ _ _ h g)
    have eq (v : ℝ) : sectionAt R z (p.1.1.2-d,v) = sectionAt R z (p.1.1.2,v) :=
      ((periodic e v).int_mul k).sub_eq _
    simp only [eq] at m
    unfold step
    refine le_trans (le_of_eq ?_) m
    congr 1
    abel
  have c := (section_smooth e).continuous
  have pos : 0 < ‖sectionAt R z (a,t) - sectionAt R z (b,t)‖/4 :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) (by norm_num)
  have h := (show Continuous (fun p : (Plane × ℝ) × ℝ =>
    ‖step R z p.1.2 p.2 p.1.1.1 - step R z p.1.2 p.2 p.1.1.2‖) by unfold step; fun_prop)
  have g := (show Continuous (fun p : (Plane × ℝ) × ℝ =>
    ‖sectionAt R z (p.1.1.1,p.1.2) - sectionAt R z (p.1.1.2,p.1.2)‖/4) by fun_prop)
  exact (h.continuousAt.eventually_lt g.continuousAt (by simpa [step] using pos)).mono
    fun _ l => l.le

/-- A single short angular step works through one full turn. -/
theorem uniform_step (e : EmbeddedTorus R z) :
    ∃ δ > (0:ℝ), ∀ t ∈ Icc 0 (2*π), ∀ s : ℝ, |s| < δ →
      ∀ a ∈ Icc 0 (2*π), ∀ b ∈ Icc 0 (2*π),
      ‖step R z t s a - step R z t s b‖ ≤
        ‖sectionAt R z (a,t) - sectionAt R z (b,t)‖/4 := by
  let T := Icc (0:ℝ) (2*π)
  let S := (T ×ˢ T) ×ˢ T
  let V := {p : (Plane × ℝ) × ℝ |
    ‖step R z p.1.2 p.2 p.1.1.1 - step R z p.1.2 p.2 p.1.1.2‖ ≤
      ‖sectionAt R z (p.1.1.1,p.1.2) - sectionAt R z (p.1.1.2,p.1.2)‖/4}
  have cp : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have sub : S ×ˢ ({0} : Set ℝ) ⊆ interior V := by
    rintro ⟨⟨⟨a,b⟩,t⟩,s⟩ ⟨_,hs⟩
    change s = 0 at hs
    subst s
    exact mem_interior_iff_mem_nhds.mpr (local_step e a b t)
  obtain ⟨U,G,_,op,hU,hG,h⟩ := generalized_tube_lemma cp isCompact_singleton isOpen_interior sub
  obtain ⟨d,pd,b⟩ := Metric.isOpen_iff.mp op 0 (hG rfl)
  refine ⟨d,pd,fun t ht s hs a ha z hz => ?_⟩
  have v : s ∈ G := b (by simpa [mem_ball,Real.dist_eq] using hs)
  exact interior_subset (h (show (((a,z),t),s) ∈ U ×ˢ G from ⟨hU ⟨⟨ha,hz⟩,ht⟩,v⟩))

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
