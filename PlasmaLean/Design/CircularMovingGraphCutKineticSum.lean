/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutGridThermalEnergy
public import PlasmaLean.Design.CircularMovingGraphCutKineticEnergy

/-! # Adding the measured species on a fixed grid -/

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

variable {W : Set Space} {M N : ℝ}
  {d s e w : ℝ → Space → ℝ} {j l : ℝ → Space → Space}
  {g : Space → ℝ} {t : ℝ}

private theorem pair_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Space → G} {L : Space → G →L[ℝ] ℝ}
    (mw : MeasurableSet W) (sub : tsupport L ⊆ W)
    (b : ∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ M) :
    ∀ᵐ x ∂volume, ‖L x (f x)‖ ≤ ‖L x‖ * M := by
  filter_upwards [(ae_restrict_iff' mw).mp b] with x hx
  by_cases z : x ∈ W
  · exact ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx z) (norm_nonneg _))
  simp [image_eq_zero_of_notMem_tsupport (mt (@sub x) z)]

private theorem pair_int {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {f : Space → G} {L : Space → G →L[ℝ] ℝ}
    (mw : MeasurableSet W) (c : Continuous L) (k : HasCompactSupport L)
    (sub : tsupport L ⊆ W) (m : Measurable f)
    (b : ∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ M) :
    Integrable (fun x => L x (f x)) volume := by
  refine ((c.norm.integrable_of_hasCompactSupport k.norm).mul_const M).mono' ?_
    (pair_bound mw sub b)
  exact (show Measurable (fun x => L x (f x)) by fun_prop).aestronglyMeasurable

open PhaseMoment

private theorem sc_sub (sg : tsupport g ⊆ W) : tsupport (scalar g) ⊆ W := by
  refine (closure_mono ?_).trans sg
  intro x hx z
  exact hx (by simp [scalar,z])

private theorem rate_int (mw : MeasurableSet W) (b : Balance W 10 M d s j)
    (cg : ContDiff ℝ ∞ g) (kg : HasCompactSupport g) (sg : tsupport g ⊆ W)
    {u v : ℝ} (hu : u ∈ Icc 0 (10:ℝ)) (hv : v ∈ Icc 0 (10:ℝ)) :
    IntervalIntegrable (testMass g s) volume u v := by
  have c : Continuous (scalar g) := cg.continuous.smul continuous_const
  have k : HasCompactSupport (scalar g) := kg.smul_right
  have m : StronglyMeasurable (testMass g s) :=
    StronglyMeasurable.integral_prod_right
      ((cg.continuous.measurable.comp measurable_snd).mul b.measurable).stronglyMeasurable
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound measure_Ioc_lt_top m.aestronglyMeasurable
    (∫ x, ‖scalar g x‖ * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact norm_integral_le_of_norm_le
    ((c.norm.integrable_of_hasCompactSupport k.norm).mul_const M)
    (pair_bound mw (sc_sub sg) (b.source t (uIcc_subset_Icc hu hv (Ioc_subset_Icc_self ht))))


private theorem pair_add {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {f h : Space → G} {L : Space → G →L[ℝ] ℝ}
    (mw : MeasurableSet W) (c : Continuous L) (k : HasCompactSupport L)
    (sub : tsupport L ⊆ W) (m : Measurable f) (n : Measurable h)
    (b : ∀ᵐ x ∂volume.restrict W, ‖f x‖ ≤ M) (a : ∀ᵐ x ∂volume.restrict W, ‖h x‖ ≤ N) :
    (∫ x, L x (f x + h x)) = (∫ x, L x (f x)) + ∫ x, L x (h x) := by
  simp_rw [map_add]
  exact integral_add (pair_int mw c k sub m b) (pair_int mw c k sub n a)

/-- Addition preserves the actual source and the current. -/
theorem Balance.add (mw : MeasurableSet W) (a : Balance W 10 M d s j)
    (b : Balance W 10 N e w l) :
    Balance W 10 (M+N) (d+e) (s+w) (j+l) := by
  refine ⟨a.duration,add_nonneg a.pos b.pos,a.measurable.add b.measurable,
    a.current.add b.current,?_,?_,?_,?_⟩
  · intro t ht
    refine ⟨(a.density t ht).1.add (b.density t ht).1,?_⟩
    filter_upwards [(a.density t ht).2,(b.density t ht).2] with x hx hy
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  · intro t ht
    filter_upwards [a.source t ht,b.source t ht] with x hx hy
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  · intro t ht
    filter_upwards [a.flux t ht,b.flux t ht] with x hx hy
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  intro g cg kg sg
  have c : Continuous (scalar g) := cg.continuous.smul continuous_const
  have k : HasCompactSupport (scalar g) := kg.smul_right
  have ed (t) (ht : t ∈ Icc (0:ℝ) 10) :
      testMass g (d+e) t = testMass g d t + testMass g e t :=
    pair_add mw c k (sc_sub sg) (a.density t ht).1 (b.density t ht).1
      (a.density t ht).2 (b.density t ht).2
  have es (t) (ht : t ∈ Icc (0:ℝ) 10) :
      testMass g (s+w) t = testMass g s t + testMass g w t :=
    pair_add mw c k (sc_sub sg) (f := s t) (h := w t)
      (a.measurable.comp ((measurable_const (a := t)).prodMk measurable_id))
      (b.measurable.comp ((measurable_const (a := t)).prodMk measurable_id))
      (a.source t ht) (b.source t ht)
  have ej (t) (ht : t ∈ Icc (0:ℝ) 10) :
      testFlux g (j+l) t = testFlux g j t + testFlux g l t :=
    pair_add mw (cg.continuous_fderiv (by simp)) (kg.fderiv ℝ)
      ((tsupport_fderiv_subset ℝ).trans sg) (f := j t) (h := l t)
      (a.current.comp ((measurable_const (a := t)).prodMk measurable_id))
      (b.current.comp ((measurable_const (a := t)).prodMk measurable_id))
      (a.flux t ht) (b.flux t ht)
  obtain ⟨i,y⟩ := a.weak g cg kg sg
  obtain ⟨o,z⟩ := b.weak g cg kg sg
  have tI : [[(0:ℝ),10]] = Icc 0 10 := uIcc_of_le (by norm_num)
  refine ⟨(i.add o).congr (fun t ht => (ej t (tI ▸ uIoc_subset_uIcc ht)).symm),?_⟩
  intro u hu v hv
  have sub := uIcc_subset_Icc hu hv
  have sub' := sub
  rw [← tI] at sub'
  rw [ed v hv,ed u hu,intervalIntegral.integral_congr (fun t ht => es t (sub ht)),
    intervalIntegral.integral_congr (fun t ht => ej t (sub ht)),
    intervalIntegral.integral_add (rate_int mw a cg kg sg hu hv) (rate_int mw b cg kg sg hu hv),
    intervalIntegral.integral_add (i.mono_set sub') (o.mono_set sub')]
  linarith only [y u hu v hv,z u hu v hv]

theorem Cube.Weak.add (mw : MeasurableSet W) (a : Cube.Weak W d) (b : Cube.Weak W e) :
    Cube.Weak W (d + e) := by
  obtain ⟨M,s,j,a⟩ := a
  obtain ⟨N,w,l,b⟩ := b
  exact ⟨_,_,_,a.add mw b⟩

theorem Balance.grow (a : Balance W 10 M d s j) (p : M ≤ N) :
    Balance W 10 N d s j where
  duration := a.duration
  pos := a.pos.trans p
  measurable := a.measurable
  current := a.current
  density t ht := ⟨(a.density t ht).1,(a.density t ht).2.mono fun _ e => e.trans p⟩
  source t ht := (a.source t ht).mono fun _ e => e.trans p
  flux t ht := (a.flux t ht).mono fun _ e => e.trans p
  weak := a.weak

theorem Balance.four (mw : MeasurableSet W) {f S : Fin 4 → ℝ → Space → ℝ}
    {J : Fin 4 → ℝ → Space → Space} (a : ∀ i, ∃ M, Balance W 10 M (f i) (S i) (J i)) :
    ∃ M, Balance W 10 M (∑ i, f i) (∑ i, S i) (∑ i, J i) := by
  choose m v using a
  simp only [Fin.sum_univ_four]
  exact ⟨_,Balance.add mw (Balance.add mw (Balance.add mw (v _) (v _)) (v _)) (v _)⟩

theorem Cube.Weak.four (mw : MeasurableSet W) {f : Fin 4 → ℝ → Space → ℝ}
    (a : ∀ i, Cube.Weak W (f i)) : Cube.Weak W (∑ i, f i) := by
  rw [Fin.sum_univ_four]
  exact Cube.Weak.add mw (Cube.Weak.add mw (Cube.Weak.add mw (a _) (a _)) (a _)) (a _)

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
