/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticMoment

/-! # Smooth compact cutoffs for the local magnetic coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

open InnerProductSpace

structure Smooth (k : Collar B) : Prop where
  level : ∀ x ∈ k.Ω, ContDiffAt ℝ ∞ k.h x
  correction : ∀ x ∈ k.Ω, ContDiffAt ℝ ∞ (corrector B k.g) x

structure Mask (k : Collar B) where
  η : Space → ℝ
  smooth : ContDiff ℝ ∞ η
  on : ∀ x ∈ k.strip (k.δ/2), η =ᶠ[𝓝 x] fun _ => 1
  off : ∀ x ∉ k.Ω, η =ᶠ[𝓝 x] fun _ => 0
  range : ∀ x, η x ∈ Icc 0 1

theorem strip_closed (k : Collar B) (r : ℝ) : IsClosed (k.strip r) :=
  k.continuous.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic

theorem mask_exists (k : Collar B) (g : IsCompact (closure k.Ω)) : Nonempty (Mask k) := by
  have j := k.strip_subset (half_lt_self k.positive)
  let T := k.strip (k.δ/2)
  have cp := g.of_isClosed_subset (strip_closed k (k.δ/2))
    (show T ⊆ closure k.Ω from fun _ a => a.1)
  obtain ⟨δ,p,i⟩ := cp.exists_cthickening_subset_open k.domain j
  obtain ⟨η,c,u,b,m⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' p (half_lt_self p) T)
  refine ⟨η,by simpa using c,?_,?_,fun x => u (mem_range_self x)⟩
  · intro x a
    have e : x ∈ thickening (δ/2) T := self_subset_thickening (half_pos p) T a
    filter_upwards [isOpen_thickening.mem_nhds e] with y w
    exact (m y).mp (thickening_subset_cthickening _ _ w)
  intro x a
  apply notMem_tsupport_iff_eventuallyEq.mp
  unfold tsupport
  rw [b]
  exact fun t => a (i (closure_minimal (thickening_subset_cthickening _ _)
    isClosed_cthickening t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Mask.localize (m : Mask k) (f : Space → E) : Space → E := fun x => m.η x • f x

theorem Mask.regular (m : Mask k) {f : Space → E}
    (h : ∀ x ∈ k.Ω, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (m.localize f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases a : x ∈ k.Ω
  · exact m.smooth.contDiffAt.smul (h x a)
  refine (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq ?_
  filter_upwards [m.off x a] with z e
  rw [localize,e,zero_smul]

theorem Mask.inside (m : Mask k) (f : Space → E) {x : Space}
    (a : x ∈ k.strip (k.δ/2)) : m.localize f =ᶠ[𝓝 x] f := by
  filter_upwards [m.on x a] with z e
  rw [localize,e,one_smul]

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
