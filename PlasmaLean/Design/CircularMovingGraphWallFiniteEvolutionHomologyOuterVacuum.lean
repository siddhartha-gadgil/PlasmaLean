/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRigidity

/-! # Vacuum rigidity for a fixed torus with arbitrary changing labels -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


theorem unique_field {D : Set Space} {Φ : Space ≃ₜ Space}
    (a : Side D Z) (g : Chart W V Φ) (b : Gap.Static D Z Φ X)
    (c : Gap.Static D Z Φ Y) : X =ᵐ[volume.restrict (Φ '' D)] Y := by
  obtain ⟨L,h,_,f⟩ := least_vacuum a g
  have e (B) (s : Gap.Static D Z Φ B) : B =ᵐ[volume.restrict (Φ '' D)] L := by
    apply (f B s.flux).2.mp
    apply le_antisymm (s.least (R := fun _ => Φ) (t := 0) a h)
    rw [(f B s.flux).1]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  exact (e X b).trans (e Y c).symm

theorem fixed_track (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, m.gap t '' frontier (core v.S v.w) = frontier (core v.S v.w))
    (ht : t ∈ I) : Track (core v.S v.w) W (Homeomorph.refl _) (m.gap t) := by
  let Q := fun s => m.gap (s*t)
  have c : Regular Q := w.motion.gap.comp
    ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  apply track_of_path v.dom.oo c
  · simpa only [Q,zero_mul] using w.launch.2.2
  · simp only [Q,one_mul]
  intro s hs
  have b := segment_mem hn z ht hs
  have d := w.motion.chart _ b
  exact ⟨d.fixed,d.keep,by simpa only [Homeomorph.refl_apply,image_id] using h _ b⟩

include u in
theorem fixed_vacuum (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, m.gap t '' frontier (core v.S v.w) = frontier (core v.S v.w))
    (ht : t ∈ I) :
    m.gap t '' core v.S v.w = core v.S v.w ∧
    m.gap t '' (W \ core v.S v.w) = W \ core v.S v.w ∧
    ∀ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y →
      Y =ᵐ[volume.restrict (W \ core v.S v.w)] (H+v.correction.Y) := by
  have f := fixed_track w hn z h ht
  have d := w.motion.chart 0 z
  rw [w.launch.2.2] at d
  refine ⟨by simpa only [Homeomorph.refl_apply,image_id] using f.outer.symm,
    by simpa only [Homeomorph.refl_apply,image_id] using f.gap.symm,?_⟩
  intro Y e
  have c := f.static u d (w.motion.chart _ ht) e
  simpa only [Homeomorph.refl_apply,image_id] using
    unique_field (outer_side u) d c (Rest.vacuum u)

variable (pm : 0 < μ) (pq : q < p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ r, Radial (core v.R v.z) (core v.S v.w) m t r)
include u pm pq p₀ w hn z h


/-- All physical Maxwell fields in the gap retain their initial values,
modulo null sets, even if their volume coordinates depend on time. -/
theorem vacuum_rigid (ht : t ∈ I) :
    m.gap t '' core v.S v.w = core v.S v.w ∧
    m.gap t '' (W \ core v.S v.w) = W \ core v.S v.w ∧
    ∀ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y →
      Y =ᵐ[volume.restrict (W \ core v.S v.w)] (H+v.correction.Y) := by
  apply fixed_vacuum u w hn z _ ht
  intro s hs
  rw [← Faces.last u]
  exact (fixed_interface u pm pq p₀ w hn z h hs).2.1

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
