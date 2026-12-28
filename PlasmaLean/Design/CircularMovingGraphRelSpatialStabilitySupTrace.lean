/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupSlices

/-! # Closed-time essential stability of the full weak kinetic trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

namespace Supremum

open Rel.Transfer.Sensors (shift)
variable {X C C₀ : ℝ}


open Pulse.Every

theorem Sampled.closed_time (z : Sampled r V' b d C)
    (ref : ReferenceCell a s P 10 L Y V')
    (p : 0 ≤ P.A+10*N) (c : Continuous H) (sg : Sample.Singular L rate)
    (tr : Traced r u) (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∃ f : Phase → ℝ, Measurable f ∧
      (∀ᵐ x, ⇑(u t x) =ᵐ[Species.μ] fun y => f (x,y)) ∧ SlabClose b d L C Y t f := by
  have m := memLp_one_iff_integrable.mp (env_lp P p (Λ*R+10) L 1)
  have q := env_lp P p (Λ*R+10) L 2
  have a : Continuous (H ∘ Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have cb : ∀ φ, Pulse.Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      ContinuousOn (rhs r φ) (Icc 0 10) :=
    fun _ => Every.rhs r.whole pt p a.measurable
      ((a.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      masses_pos r.meas sg
  obtain ⟨f,k,w,g,lim,pair,hg⟩ := Stability.close (by norm_num) m q cb (z.slices ref p) ht
  let D := ball b d
  have md : MeasurableSet D := measurableSet_ball
  have fd : volume D ≠ ⊤ := measure_ball_lt_top.ne
  have := slab_finite fd L
  obtain ⟨C,p⟩ := homogeneous_reg ref
  have l : Paired (slabMeasure D L) (fun n => homogeneous Y (w n)) (homogeneous Y t) := by
    apply paired_of_bounded (C:=C) (fun n => (p _).1) (fun n => (p _).2)
    intro z
    exact ((ref.smooth z.2.1).continuous.tendsto _).comp
      (lim.prodMk_nhds (tendsto_const_nhds (x:=z.2.2)))
  have m₀ : MeasurableSet (D ×ˢ allSlots L) :=
    md.prod (MeasurableSet.univ.prod measurableSet_closedBall)
  have j (n) : MemLp (g n) 2 (slabMeasure D L) := (slice_lp q (hg n).1).restrict _
  have i : MemLp f 2 (slabMeasure D L) := (slice_lp q k).restrict _
  have v := (pair.restrict m₀).sub l j (fun n => homogeneous_lp ref fd (w n)) i
    (homogeneous_lp ref fd t)
  refine ⟨f,k.meas,identify tr ht m k,v.essential
    (fun n => (j n).sub (homogeneous_lp ref fd (w n))) (i.sub (homogeneous_lp ref fd t)) ?_⟩
  exact Eventually.of_forall fun n => (hg n).2

theorem Close.of_slots {u v : Cell} (p : 0 ≤ C) (a : confined L u) (b : confined L v)
    (h : ∀ i : Fin 6, ∀ᵐ p ∂Average.ν L, |u (i,p)-v (i,p)| ≤ C) : Close u v C := by
  have m : MeasurableSet {z | |u z-v z| ≤ C} := by
    simp only [← Real.norm_eq_abs]
    exact measurableSet_le ((Lp.stronglyMeasurable u).measurable.sub
      (Lp.stronglyMeasurable v).measurable).norm measurable_const
  unfold Close
  rw [Measure.ae_prod_iff_ae_ae m,Measure.ae_count_iff]
  intro i
  filter_upwards [species_ae a i,species_ae b i,
    (ae_restrict_iff' measurableSet_closedBall).mp (h i)] with y l j g
  by_cases t : y ∈ closedBall (0:Space) L
  · exact g t
  rw [l t,j t,sub_zero,abs_zero]
  exact p

theorem Sampled.trace (z : Sampled r V' b d C)
    (ref : ReferenceCell a s P 10 L Y V')
    (p : 0 ≤ P.A+10*N) (c : Continuous H) (sg : Sample.Singular L rate)
    (tr : Traced r u) (pc : 0 ≤ C) (t : ℝ) (ht : t ∈ Icc 0 10) :
    ∀ᵐ x ∂volume.restrict (ball b d), Close (u t x) (V' t) C := by
  obtain ⟨f,m,e,h⟩ := z.closed_time ref p c sg tr t ht
  have l := (slice_ae (slab_meas m ref t C)).mp h
  filter_upwards [ae_restrict_of_ae e,l] with x j i
  apply Close.of_slots pc (tr.support t x) (ref.cap t ht)
  intro n
  filter_upwards [ae_restrict_of_ae (species_ae j n),
    ae_restrict_of_ae (species_ae (ref.agrees t ht) n),i n] with v y a k
  rw [y,a]
  exact k

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
