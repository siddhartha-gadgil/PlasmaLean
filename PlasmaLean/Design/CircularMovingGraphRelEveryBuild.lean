/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryCells

public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySource
public import PlasmaLean.Design.CircularMovingGraphRelEveryData

/-! # All-time kinetic representatives including the terminal time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}

open Sample

abbrev width (S : ℝ) := (volume.restrict (Ioc 0 S)).prod (volume : Measure Space)

theorem in_width {p : Spacetime → Prop}
    (a : ∀ᵐ z ∂volume.restrict (slab S), p z) :
    ∀ᵐ z ∂width S, p (WithLp.toLp 2 z) := by
  have j : MeasurableSet (slab S) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst _ _ _).measurable
  have v := (WithLp.volume_preserving_toLp ℝ Space).quasiMeasurePreserving.ae
    ((ae_restrict_iff' j).mp a)
  rw [Measure.volume_eq_prod] at v
  have b : ∀ᵐ t ∂volume.restrict (Ioc 0 S), t ∈ Ioo 0 S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ S by simp [ae_iff])] with t h l
    exact ⟨h.1,lt_of_le_of_ne h.2 l⟩
  have h : width S ≤ volume.prod (volume : Measure Space) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  filter_upwards [ae_mono h v,Measure.quasiMeasurePreserving_fst.ae b] with z hj k
  exact hj k

def outputs (b : Calibrated) (P : Parameters) (m q : Fin 6 → ℝ)
    (rate : Fin 6 → ℝ → ℝ) (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (x₀ : Total)
    (U : MaxwellGroup.State) (H : Space → Space) (J : ℝ → MaxwellGroup.State) (φ : Weight) (t : ℝ) :=
  kineticRHS b P m q rate t L g x₀ U H J φ

theorem good (w : WholePulse b P m q rate S L R M g x₀ U H J) (pm : 0 ≤ M) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∃ f,
      Slice (envelope P M R L) (outputs b P m q rate L g x₀ U H J) t f ∧
      ∀ᵐ x, ⇑(Transport.stateAt L g t x) =ᵐ[Species.μ] fun y => f (x,y) := by
  obtain ⟨v,mv,ev⟩ := Discrepancy.joint_3d w.density
  filter_upwards [w.trace,w.support,Measure.ae_ae_of_ae_prod (in_width w.bounds),
    Measure.ae_ae_of_ae_prod (in_width ev)] with t tr off kt et
  let f : Phase → ℝ := fun z => v (WithLp.toLp 2 (t,z.1)) z.2
  have mf : Measurable f :=
    mv.comp (((WithLp.measurable_toLp 2 _).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have l : ∀ᵐ z ∂ν, f z ∈ Icc 0 (envelope P M R L z) := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_const mf).inter
      (measurableSet_le mf (env_meas ..)))).mpr
    filter_upwards [off,kt,et] with x o k e
    filter_upwards [k.1,k.2.1,k.2.2,e,Lp.coeFn_zero ℝ 1 Species.μ] with y b a j d z
    apply (env_iff P pm _ _).mpr
    change _ = f (x,y) at d
    rw [← d]
    refine ⟨b,a,j,fun h => ?_⟩
    exact (congrArg (fun u : Cell => u y) (o h)).trans z
  have i : Integrable f ν :=
    (memLp_one_iff_integrable.mp (env_lp P pm R L 1)).mono' mf.aestronglyMeasurable
      (l.mono fun _ j => (Real.norm_of_nonneg j.1).trans_le j.2)
  refine ⟨f,⟨mf,l,?_⟩,et⟩
  intro φ c y
  exact (pairing i (Transport.stateAt L g t) et c).symm.trans (tr _ c y)

theorem joint_agreement (w : WholePulse b P m q rate S L R M g x₀ U H J)
    {u : ℝ → Space → Cell} (mu : StronglyMeasurable (Function.uncurry u))
    (a : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x, u t x = Transport.stateAt L g t x) :
    ∀ᵐ z ∂width S, u z.1 z.2 = Transport.stateAt L g z.1 z.2 := by
  have s := w.density.stronglyMeasurable_mk.comp_measurable (WithLp.measurable_toLp 2 _)
  have h := in_width w.density.ae_eq_mk
  have j : ∀ᵐ z ∂width S, dist (u z.1 z.2)
      (w.density.mk _ (WithLp.toLp 2 z)) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mu.dist s).measurable measurable_const)).mpr
    filter_upwards [a,Measure.ae_ae_of_ae_prod h] with t b e
    filter_upwards [b,e] with x v l
    exact dist_eq_zero.mpr (v.trans l)
  filter_upwards [j,h] with y e l
  exact (dist_eq_zero.mp e).trans l.symm

theorem build (w : WholePulse b P m q rate S L R M g x₀ U H J) (ps : 0 < S) (pm : 0 ≤ M)
    (cb : ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) →
      ContinuousOn (fun t => kineticRHS b P m q rate t L g x₀ U H J φ) (Icc 0 S)) :
    ∃ u, Traces b P m q rate S L R M g x₀ U H J u := by
  have ih := memLp_one_iff_integrable.mp (env_lp P pm R L 1)
  have h := good w pm
  have a (t) (ht : t ∈ Icc 0 S) := slices ps ih (env_lp P pm R L 2) (B:=outputs b P m q rate L g x₀ U H J)
    cb (h.mono fun _ ⟨f,j,_⟩ => ⟨f,j⟩) ht
  have me := canonical_meas ps ih cb a
  let u := cells P pm R L me
  have mu := cells_meas P pm R L me
  have j := cells_bound P pm R L me
  have ae : ∀ᵐ t ∂volume.restrict (Ioc 0 S), ∀ᵐ x, u t x = Transport.stateAt L g t x := by
    filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t ⟨f,l,q⟩ ht
    filter_upwards [q,cells_eq P pm R L me (canonical_eq ps ih me (Ioc_subset_Icc_self ht) l)
      l.bound] with x e b
    exact Lp.ext (b.trans e.symm)
  refine ⟨u,mu,fun t x => (j t x).1,fun t x => (j t x).2.1,
    fun t x => (j t x).2.2.1,fun t x => (j t x).2.2.2,joint_agreement w mu ae,ae,?_⟩
  intro t ht φ c d
  obtain ⟨f,l⟩ := a t ht
  exact (pairing (l.int ih) (u t) (cells_eq P pm R L me (canonical_eq ps ih me ht l)
    l.bound) c).trans (l.test φ c d)

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
