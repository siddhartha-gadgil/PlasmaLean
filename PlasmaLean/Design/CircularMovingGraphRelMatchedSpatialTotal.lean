/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSpatialSmooth

/-! # Spatial assembly into the physical six-species phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge Flight.Species Kernel

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)
  {Ω : Set Space} {q η K : ℝ}
variable {d : Data}

theorem continuous_launch (q : ℝ) (h : Regular Ω d) (e : Admissible η K d) :
    Continuous (launch z q d) := by
  rw [continuous_iff_continuousAt]
  intro p
  have first : Continuous (fun y : Flight.Species.Phase => (y.1,y.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have second : Continuous (fun y : Flight.Species.Phase => y.2.1) :=
    continuous_fst.comp continuous_snd
  have c := (smooth_launch z q h e p.2.1).smooth.continuous.comp first
  exact c.continuousAt.congr ((second.continuousAt.eventually
    (isOpen_discrete {_} |>.mem_nhds rfl)).mono fun y b => by
      change launch z q d (y.1,p.2.1,y.2.2) = launch z q d (y.1,y.2.1,y.2.2)
      rw [show y.2.1 = p.2.1 from b])

/-- A single joint launch, viewed as pointwise neutral seeds and as
the integrable datum to which the kinetic evolution applies. -/
structure SpatialLaunch (q Rₘ C K : ℝ) (Ω : Set Space) (d : Data) where
  seed : Space → Flight.Species.Seed (charges q)
  prepared : ∀ x, Prepared z q (d.scale x) (d.pressure x) Rₘ C (d.current x)
    (d.stress x) (seed x)
  smooth : ∀ i, Flat (Gas Ω) (fun y => launch z q d (y.1,i,y.2))
  support : ∀ p, launch z q d p ≠ 0 → p.1 ∈ Ω ∧ ‖p.2.2‖ ≤ Rₘ
  cap : ∀ p, launch z q d p ∈ Icc (0:ℝ) (C * K)
  compact : HasCompactSupport (launch z q d)
  total : Flight.Species.Total
  law : ∀ᵐ p ∂Flight.Species.ν, total p = launch z q d p
  maxwell : ∀ᵐ x, (∫ y, total (x,y) * charges q y.1 ∂Flight.Species.μ) = 0 ∧
    Flight.Species.current masses (charges q) masses_pos total x = electric (d.current x)

theorem spatial_launch (hq : 0 < q) :
    ∃ η Rₘ C : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < Rₘ ∧ 0 < C ∧
      ∀ (Ω : Set Space) (K : ℝ) (d : Data), Regular Ω d → Admissible η K d →
        Nonempty (SpatialLaunch z q Rₘ C K Ω d) := by
  obtain ⟨η,Rₘ,C,i,j,k,c,p⟩ := calibrated_tolerance z hq
  refine ⟨η,Rₘ,C,i,j,k,c,?_⟩
  intro Ω K d h e
  choose g hg using fun x => p _ (e.scale x) _ (e.pressure x) _ _ (e.stress x) (e.current x)
  have eq : ∀ y : Flight.Species.Phase, launch z q d y = (g y.1).val y.2 :=
    fun y => congrFun (hg y.1).profile.symm _
  have s : ∀ y, launch z q d y ≠ 0 → y.1 ∈ Ω ∧ ‖y.2.2‖ ≤ Rₘ := by
    intro y hy
    constructor
    · exact by_contra fun b => hy ((smooth_launch z q h e y.2.1).zero (y.1,y.2.2)
        fun t => b t.1)
    rw [eq] at hy
    exact ((hg y.1).radius y.2 hy).trans
      (mul_le_of_le_one_left k.le (e.scale y.1).2)
  have m : HasCompactSupport (launch z q d) := by
    refine HasCompactSupport.intro
      (h.compact.prod (isCompact_univ.prod (isCompact_closedBall 0 Rₘ))) ?_
    intro y hy
    exact by_contra fun b => hy ⟨subset_closure (s y b).1,mem_univ _,
      mem_closedBall_zero_iff.mpr (s y b).2⟩
  have l : Integrable (launch z q d) Flight.Species.ν :=
    (continuous_launch z q h e).integrable_of_hasCompactSupport m
  refine ⟨g,hg,smooth_launch z q h e,s,?_,m,l.toL1 _,l.coeFn_toL1,
    observables z (Eventually.of_forall hg) _ (l.coeFn_toL1.trans (Eventually.of_forall eq))⟩
  intro y
  rw [eq]
  exact ⟨(g y.1).nonneg _, ((hg y.1).cap y.2).trans (mul_le_mul_of_nonneg_left (e.cap y.1) c.le)⟩

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
