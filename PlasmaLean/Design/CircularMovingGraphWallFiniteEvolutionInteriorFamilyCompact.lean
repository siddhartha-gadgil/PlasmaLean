/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilySmall

/-! # Uniform dependence of spatial jets on a compact observation region -/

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

namespace Interior.MHD

open Hyperbolic

variable {Λ ι : Type} [TopologicalSpace Λ] [Fintype ι] {Z : Λ → ℝ → Profile ι}
    {E : Set (ℝ × Space)} {T ε : ℝ}

theorem compact_jet (d : ContinuousJets Z T) (v : Λ) (k : IsCompact E)
    (p : ∀ z ∈ E, |z.1| < T) (e : 0 < ε) :
    ∀ᶠ b in 𝓝 v, ∀ i, ∀ w ∈ words 4, ∀ z ∈ E,
      |Limit.jet (Z b z.1) i w z.2 - Limit.jet (Z v z.1) i w z.2| < ε := by
  apply eventually_all.mpr
  intro i
  apply (eventually_all_finset _).mpr
  intro w hw
  let g (z : Λ × ℝ × Space) := Limit.jet (Z z.1 z.2.1) i w z.2.2
  let h (z : Λ × ℝ × Space) := (v,z.2)
  let W := {z | |g z - g (h z)| < ε}
  have m : {v} ×ˢ E ⊆ interior W := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    change b = v at hb
    subst b
    apply mem_interior_iff_mem_nhds.mpr
    have c : ContinuousAt g (v,z) := d v _ (p z hz) _ i w (mem_words.mp hw)
    have a : ContinuousAt (g ∘ h) (v,z) := c.comp (f := h) (x := (v,z))
      (show ContinuousAt h (v,z) from (continuous_const.prodMk continuous_snd).continuousAt)
    exact (c.sub a).abs (gt_mem_nhds (show |g (v,z) - g (v,z)| < ε by simpa))
  obtain ⟨U,V,o,_,a,b,s⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior m
  filter_upwards [o.mem_nhds (a (mem_singleton _))] with q hq
  intro z hz
  exact show (q,z) ∈ W from interior_subset (s ⟨hq,b hz⟩)

omit [Fintype ι] in
theorem jet_equal {x : Space} {f g : Profile ι} (q : f =ᶠ[𝓝 x] g)
    (i : ι) (w : Limit.Word) :
    Limit.jet f i w x = Limit.jet g i w x := by
  induction w generalizing x with
  | nil => exact congrFun q.self_of_nhds i
  | cons a w ih =>
    have m : Limit.jet f i w =ᶠ[𝓝 x] Limit.jet g i w :=
      q.eventually_nhds.mono fun _ h => ih h
    change fderiv ℝ (Limit.jet f i w) x (coordVec a) =
      fderiv ℝ (Limit.jet g i w) x (coordVec a)
    rw [m.fderiv_eq]

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
