/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutScale
public import PlasmaLean.Design.CircularMovingGraphBurnSpatial

/-! # Exact measurements on the realized conducting-wall device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts


open Burn.Operating

theorem wall_observations {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {K W U V D : Set Space} {l μ p q C b : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space} {v : TraceVacuum l j A B G F}
    (data : WallData v H μ p q b i o U V D W Ψ C) :
    ∃ S, Regular S ∧ closure S ⊆ core v.R v.z ∧ ∃ c M : ℝ, 0 < c ∧ c < M ∧
      ∀ᶠ L : ℝ in atTop, ∃ E Z, Observes (core v.R v.z) (core v.S v.w) W S c M L E Z := by
  obtain ⟨g,h⟩ := matching_geometry v.dom.oi v.dom.oo v.dom.co v.nested
    ⟨_,data.pressure.2.1⟩ (fun e => v.dom.co.ne_univ (by rw [e,closure_univ]))
  have p := g.pos
  have a := g.inner
  have b := g.outer
  rw [h.total] at p
  rw [h.fraction] at a b
  exact observations (regular_core v.dom.inner v.dom.ci) (regular_core v.dom.outer v.dom.co)
    v.dom.nested (by simpa using (lt_div_iff₀ p).mp a) ((div_lt_one p).mp b) data.wall.op data.gap

variable {A O E B : Set Space} {U : ℝ → Set Space}

def Nested.geometry (n : Nested A O E B U) : Geometry :=
  let p := n.inner.trans (n.middle.trans n.outer)
  ⟨volume.real E,volume.real A/volume.real E,p,div_pos n.inner p,
    (div_lt_one p).mpr (n.middle.trans n.outer)⟩

theorem Nested.first_mem (n : Nested A O E B U) : n.geometry.θ ∈ Icc (0:ℝ) 1 :=
  ⟨n.geometry.inner.le,n.geometry.outer.le⟩

theorem Nested.positive_input (n : Nested A O E B U) {w : ℝ → Space → ℝ}
    (i : ∀ t ∈ Burn.Operating.I, IntegrableOn (w t) E volume)
    (a : ∀ t ∈ Burn.Operating.I, ∀ᵐ x ∂volume, 0 ≤ w t x) :
    PositiveInput (fun r t => ∫ x in U r, w t x) := by
  intro t ht
  refine ⟨volume,U,w t,n.mono.mono Ioc_subset_Icc_self,?_,a t ht,
    fun r hr => ⟨(n.reg _ (Ioc_subset_Icc_self hr)).op.measurableSet,rfl⟩⟩
  rw [n.last]
  exact i t ht

theorem Nested.design_counts (n : Nested A O E B U) {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) :
    n.geometry.core r = 10^20 * volume.real (U r ∩ A) ∧
    n.geometry.shell r = 9*10^19 * volume.real (U r \ A) := by
  have m := n.first_mem
  have e : U n.geometry.θ = A := n.first
  have a : volume.real A = n.geometry.θ * volume.real E := by
    calc
      _ = volume.real (U n.geometry.θ) := by rw [e]
      _ = _ := n.size _ m
  have y : n.geometry.V = volume.real E := rfl
  rw [Geometry.core,Geometry.shell,y]
  rcases le_total r n.geometry.θ with s|s
  · have sub := (n.mono h m s).trans e.subset
    rw [inter_eq_self_of_subset_left sub,sdiff_eq_empty.mpr sub,min_eq_left s,
      max_eq_right (sub_nonpos.mpr s),n.size _ h,measureReal_empty]
    constructor <;> ring
  have sub := e.symm.subset.trans (n.mono m h s)
  have ma := (n.reg _ m).op.measurableSet
  rw [e] at ma
  rw [inter_eq_self_of_subset_right sub,measureReal_sdiff sub ma (n.reg _ h).bd.measure_lt_top.ne,
    n.size _ h,min_eq_right s,max_eq_left (sub_nonneg.mpr s),a]
  constructor <;> ring


theorem Nested.occupied_counts (n : Nested A O E B U) {r : ℝ} (h : r ∈ Icc (0:ℝ) 1) :
    n.geometry.count r =
      10^20 * volume.real (U r ∩ A) +
      9*10^19 * volume.real (U r ∩ (O \ A)) +
      9*10^19 * volume.real (U r \ O) := by
  have y : volume.real O / volume.real E ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (n.inner.trans n.middle) n.geometry.pos).le,(div_lt_one n.geometry.pos).mpr n.outer |>.le⟩
  have x := n.mono n.first_mem y
    (div_le_div_of_nonneg_right n.middle.le n.geometry.pos.le)
  have z : U n.geometry.θ = A := n.first
  rw [z,n.second] at x
  have m := (n.reg _ y).op.measurableSet
  rw [n.second] at m
  have a : U r \ A = U r ∩ (O \ A) ∪ U r \ O := by grind
  have fm : volume (U r) ≠ ⊤ := (n.reg _ h).bd.measure_lt_top.ne
  rw [Geometry.count,(n.design_counts h).1,(n.design_counts h).2,a,
    measureReal_union (by grind) ((n.reg _ h).op.measurableSet.diff m)
      (measure_ne_top_of_subset inter_subset_left fm) (measure_ne_top_of_subset sdiff_subset fm)]
  ring

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
