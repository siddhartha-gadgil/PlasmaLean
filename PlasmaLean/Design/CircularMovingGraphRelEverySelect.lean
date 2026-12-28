/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryRegular

/-! # Canonical simultaneous traces by recovery with shrinking test kernels -/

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

def temporal (ps : 0 < S) : ContDiffBump (0:ℝ) := ⟨S,S+1,ps,by linarith⟩

def approx (n : ℕ) : ContDiffBump (0:Eu) :=
  ⟨(n+1:ℝ)⁻¹/2,(n+1:ℝ)⁻¹,by positivity,half_lt_self (by positivity)⟩

def canonical (ps : 0 < S) (B : Weight → ℝ → ℝ) (t : ℝ) (x : Phase) :=
  limUnder atTop fun n =>
    B (probeAt x.2.1 (temporal ps) (approx n) (WithLp.toLp 2 (x.1,x.2.2)))
      (projIcc 0 S ps.le t)

theorem temporal_one {t : ℝ} (ps : 0 < S) (ht : t ∈ Icc 0 S) : temporal ps t = 1 :=
  (temporal ps).one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2)

theorem canonical_meas (ps : 0 < S) (ih : Integrable h ν)
    (cb : ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) → ContinuousOn (B φ) (Icc 0 S))
    (s : ∀ t ∈ Icc 0 S, ∃ f, Slice h B t f) :
    Measurable (Function.uncurry (canonical ps B)) := by
  let a (n : ℕ) (i : Fin 6) (t : ℝ) (y : Eu) :=
    B (probeAt i (temporal ps) (approx n) y) (projIcc 0 S ps.le t)
  have m (n i) : Measurable (Function.uncurry (a n i)) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro y
      obtain ⟨r,l⟩ := probe_test i (temporal ps) (approx n) y
      exact (continuousOn_iff_continuous_domRestrict.mp (cb _ r l)).comp continuous_projIcc
    intro t
    let z := projIcc 0 S ps.le t
    obtain ⟨f,q⟩ := s z z.property
    have e : a n i t = smooth (approx n) f i := funext fun x =>
      (q.smooth_eq ih _ _ _ _ (temporal_one ps z.property)).symm
    rw [e]
    have l : Measurable (part f i) := q.meas.comp
      ((WithLp.continuous_fst ..).measurable.prodMk
        (measurable_const.prodMk (WithLp.continuous_snd ..).measurable))
    have j : Measurable (Function.uncurry (fun x y : Eu =>
        (approx n).normed volume y * part f i (x-y))) :=
      (((approx n).contDiff_normed (n:=2)).continuous.measurable.comp measurable_snd).mul
        (l.comp (measurable_fst.sub measurable_snd))
    exact (j.stronglyMeasurable.integral_prod_right (ν:=volume)).measurable
  have k (n) : Measurable (fun y : ℝ × Phase => a n y.2.2.1 y.1
      (WithLp.toLp 2 (y.2.1,y.2.2.2))) := by
    have j : Measurable (Function.uncurry (fun i => Function.uncurry (a n i))) :=
      measurable_from_prod_countable_right (m n)
    exact j.comp (measurable_snd.snd.fst.prodMk (measurable_fst.prodMk
      ((WithLp.measurable_toLp 2 _).comp (measurable_snd.fst.prodMk measurable_snd.snd.snd))))
  exact (StronglyMeasurable.limUnder (l:=atTop) fun n => (k n).stronglyMeasurable).measurable

theorem canonical_eq (ps : 0 < S) (ih : Integrable h ν)
    (me : Measurable (Function.uncurry (canonical ps B))) {f : Phase → ℝ} {t : ℝ}
    (ht : t ∈ Icc 0 S) (a : Slice h B t f) : canonical ps B t =ᵐ[ν] f := by
  suffices g : ∀ᵐ x ∂(Measure.count : Measure (Fin 6)).prod (volume : Measure Point),
      canonical ps B t (regroup x) = f (regroup x) from
    regroup_map.symm.quasiMeasurePreserving.ae g
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (me.of_uncurry_left.comp regroup.measurable) (a.meas.comp regroup.measurable))).mpr
  apply Measure.ae_count_iff.mpr
  intro i
  have l : Tendsto (fun n => (approx n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => by simp [approx])
  have p : ∀ᵐ y, Tendsto (fun n => smooth (approx n) f i y) atTop (𝓝 (part f i y)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable l
      (K:=2) (Eventually.of_forall fun n => by simp [approx]; linarith) (a.part_int ih i).locallyIntegrable
  filter_upwards [(WithLp.volume_preserving_toLp Space Space).quasiMeasurePreserving.ae p]
    with y hy
  change Tendsto (fun n => smooth (approx n) f i (WithLp.toLp 2 y)) atTop _ at hy
  simp_rw [fun n => a.smooth_eq ih i (temporal ps) (approx n) (WithLp.toLp 2 y) (temporal_one ps ht)] at hy
  change canonical ps B t (y.1,i,y.2) = f (y.1,i,y.2)
  simp only [canonical,projIcc_of_mem _ ht]
  exact hy.limUnder_eq

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
