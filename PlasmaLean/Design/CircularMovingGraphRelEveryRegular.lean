/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryWeak

/-! # Measurability across all times via mollification of test traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every


variable {S : ℝ} {h : Phase → ℝ} {B : Weight → ℝ → ℝ}

def regroup : (Fin 6 × Point) ≃ᵐ Phase :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc)

theorem regroup_map : MeasurePreserving regroup (Measure.count.prod volume) ν := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp
      (measurePreserving_prodAssoc _ _ _).symm)

theorem Slice.int {t : ℝ} {f : Phase → ℝ} (a : Slice h B t f) (ih : Integrable h ν) :
    Integrable f ν :=
  ih.mono' a.meas.aestronglyMeasurable
    (a.bound.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)

abbrev Eu := WithLp 2 Point

def part (f : Phase → ℝ) (i : Fin 6) (x : Eu) := f (x.fst,i,x.snd)

theorem Slice.part_int {t : ℝ} {f : Phase → ℝ} (a : Slice h B t f) (ih : Integrable h ν)
    (i : Fin 6) : Integrable (part f i) := by
  exact (WithLp.volume_preserving_ofLp Space Space).integrable_comp_of_integrable
    (Measure.ae_count_iff.mp (regroup_map.integrable_comp_of_integrable
      (a.int ih)).prod_right_ae i)

def probeAt (i : Fin 6) (β : ContDiffBump (0:ℝ)) (d : ContDiffBump (0:Eu)) (x : Eu) :
    Weight := fun j y =>
  if j = i then β y.1 * d.normed volume (x - WithLp.toLp 2 y.2) else 0

theorem probe_test (i : Fin 6) (β : ContDiffBump (0:ℝ)) (d : ContDiffBump (0:Eu)) (x : Eu) :
    Test (probeAt i β d x) ∧ ∀ j, ContDiff ℝ 2 (probeAt i β d x j) := by
  have cd (j) : ContDiff ℝ 2 (probeAt i β d x j) := by
    unfold probeAt
    by_cases ji : j = i
    · simp only [ite_eq_left ji]
      exact (β.contDiff.comp contDiff_fst).mul ((d.contDiff_normed (n:=2)).comp
        (contDiff_const.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).symm.contDiff.comp
          contDiff_snd)))
    simp only [ite_eq_right ji]
    exact contDiff_const
  refine ⟨⟨fun j => (cd j).continuous,fun j => ?_⟩,cd⟩
  have k : HasCompactSupport (d.normed volume) := d.hasCompactSupport_normed
  apply HasCompactSupport.intro (β.hasCompactSupport.isCompact.prod
    (k.isCompact.image (show Continuous (fun y => WithLp.ofLp (x - y)) by fun_prop)))
  intro y hy
  by_cases ji : j = i
  · simp only [probeAt,ite_eq_left ji]
    by_contra n
    obtain ⟨l,r⟩ := mul_ne_zero_iff.mp n
    exact hy ⟨subset_tsupport _ l,_,subset_tsupport _ r,by simp⟩
  simp [probeAt,ji]

def smooth (d : ContDiffBump (0:Eu)) (f : Phase → ℝ) (i : Fin 6) (x : Eu) :=
  convolution (d.normed volume) (part f i) (ContinuousLinearMap.lsmul ℝ ℝ) volume x

theorem Slice.smooth_eq {t : ℝ} {f : Phase → ℝ} (a : Slice h B t f) (ih : Integrable h ν)
    (i : Fin 6) (β : ContDiffBump (0:ℝ)) (d : ContDiffBump (0:Eu)) (x : Eu)
    (ht : β t = 1) : smooth d f i x = B (probeAt i β d x) t := by
  have : (volume : Measure Eu).IsNegInvariant := Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  obtain ⟨l,j⟩ := probe_test i β d x
  have n : Integrable (fun z => f z * eval (probeAt i β d x) t z) ν := by
    obtain ⟨C,b⟩ := l.bound
    exact (a.int ih).mul_bdd (l.eval_cont t).measurable.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Complex.norm_real] using b t z)
  erw [← a.test _ l j,← regroup_map.integral_comp',integral_prod _
    (regroup_map.integrable_comp_of_integrable n),integral_count,Finset.sum_eq_single i]
  · erw [← (WithLp.volume_preserving_ofLp Space Space).integral_comp (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).toHomeomorph.measurableEmbedding
      (fun y => f (regroup (i,y)) * eval (probeAt i β d x) t (regroup (i,y))),
      smooth,convolution_eq_swap]
    apply integral_congr_ae
    filter_upwards with w
    change d.normed volume (x-w) * f (w.fst,i,w.snd) =
      f (w.fst,i,w.snd) * probeAt i β d x i (t,WithLp.ofLp w)
    simp [probeAt,ht,mul_comm]
  · intro j _ ji
    apply integral_eq_zero_of_ae
    filter_upwards with y
    change f (y.1,j,y.2) * probeAt i β d x j (t,y) = 0
    simp [probeAt,ji]
  simp
end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
