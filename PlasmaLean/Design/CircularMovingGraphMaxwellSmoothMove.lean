/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothError
public import PlasmaLean.Design.CircularMovingGraphWaveZoneFrozen
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Translation equivariance of the Maxwell group and Duhamel flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff



open Metric
open scoped ENNReal



open scoped Real RealInnerProductSpace

namespace Kernel

def phase (x ξ : Space) : ℂ := 𝐞 ⟪-x,ξ⟫

theorem shift_test (φ : Test) (x ξ : Space) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ x φ) ξ = phase x ξ • 𝓕 φ ξ := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe]
  change 𝓕 (fun y => φ (y-x)) ξ = _
  simp only [phase,sub_eq_add_neg]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ Space) φ (-x)) ξ

theorem shift_ae_test (x : Space) (φ : Test) :
    ∀ᵐ ξ, fourier (moved x (φ.toLp 2 volume)) ξ =
      phase x ξ • fourier (φ.toLp 2 volume) ξ := by
  let ψ := SchwartzMap.compSubConstCLM ℂ x φ
  have j : moved x (φ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [moved_ae x (φ.toLp 2 volume),ψ.coeFn_toLp (p:=2) (by norm_num),
      (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
        (show ∀ᵐ z, (φ.toLp 2 volume) z = φ z from φ.coeFn_toLp (p:=2) (by norm_num) volume)]
      with y i a b
    exact (i.trans b).trans a.symm

  rw [j]
  change ∀ᵐ ξ, 𝓕 (ψ.toLp 2 volume) ξ = phase x ξ • 𝓕 (φ.toLp 2 volume) ξ
  rw [SchwartzMap.toLp_fourier_eq,SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 φ).coeFn_toLp (p:=2) (by norm_num),
    (𝓕 ψ).coeFn_toLp (p:=2) (by norm_num)] with ξ i l
  rw [i,l]
  exact shift_test φ x ξ


def slide (x : Space) : State →L[ℝ] State :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume x)).toContinuousLinearMap

theorem moved_transform (x : Space) (U : State) :
    ∀ᵐ ξ, fourier (moved x U) ξ = phase x ξ • fourier U ξ := by
  have d := SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure Space))
    (F := Fiber) (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨y,hy,w⟩ := mem_closure_iff_seq_limit.mp (d U)
  choose φ hφ using hy
  rw [← funext hφ] at w
  have t : Tendsto (fun n => fourier ((φ n).toLp 2 volume)) atTop (𝓝 (fourier U)) :=
    (fourier.continuous.tendsto U).comp w
  have r : Tendsto (fun n => fourier (moved x ((φ n).toLp 2 volume))) atTop
      (𝓝 (fourier (moved x U))) :=
    ((fourier.continuous.comp (slide x).continuous).tendsto U).comp w
  obtain ⟨a,ia,ha⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  obtain ⟨b,ib,hb⟩ := (tendstoInMeasure_of_tendsto_Lp (r.comp ia.tendsto_atTop)).exists_seq_tendsto_ae
  have h : ∀ᵐ ξ, ∀ n : ℕ, fourier (moved x ((φ n).toLp 2 volume)) ξ =
      phase x ξ • fourier ((φ n).toLp 2 volume) ξ := ae_all_iff.mpr (fun n => shift_ae_test _ _)

  filter_upwards [ha,hb,h] with ξ z y e
  refine tendsto_nhds_unique (y.congr' ?_) ((z.comp ib.tendsto_atTop).const_smul (phase x ξ))
  exact Eventually.of_forall (fun n => e (a (b n)))

theorem moved_free (x : Space) (U : State) (t : ℝ) :
    moved x (free t U) = free t (moved x U) := by
  apply fourier.injective
  rw [free_spec]
  apply Lp.ext
  have j := moved_transform x (free t U)
  rw [free_spec] at j
  filter_upwards [j,moved_transform x U,act_ae t (fourier U),
    act_ae t (fourier (moved x U))] with ξ c d e f
  rw [c,e,f,d,map_smul]

theorem moved_forced (x : Space) (U : State) {g : ℝ → State} {t : ℝ}
    (i : IntervalIntegrable g volume 0 t) :
    moved x (forced U g t) = forced (moved x U) (fun s => moved x (g s)) t := by
  rw [forced,moved_free,forced]
  congr 1
  change slide x (U + ∫ s in (0:ℝ)..t, free (-s) (g s)) = _
  rw [map_add,← (slide x).intervalIntegral_comp_comm (back_int i),interaction]
  congr 1
  exact intervalIntegral.integral_congr (fun s _ => moved_free x (g s) (-s))

def relocated (x : Space) : Current →L[ℝ] Current :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume x)).toContinuousLinearMap

theorem relocated_ae (x : Space) (J : Current) : ∀ᵐ y, relocated x J y = J (y-x) :=
  Lp.coeFn_compMeasurePreserving J (measurePreserving_sub_right volume x)

theorem moved_source (k : Kernel) (x : Space) (J : Current) :
    moved x (k.source J) = k.source (relocated x J) := by
  apply Lp.ext
  filter_upwards [moved_ae x (k.source J),k.source_ae (relocated x J),
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
      (k.source_ae J)] with z a b c
  change k.source J (z-x) = ∫ y, k.f (z-x-y) • J y at c

  rw [a,c,b,← integral_sub_right_eq_self (fun y => k.f (z-x-y) • J y) x]
  apply integral_congr_ae
  filter_upwards [relocated_ae x J] with y e
  rw [e,show z-x-(y-x) = z-y by abel]

theorem moved_observe (k : Kernel) (x : Space) (U : State) (z : Space) :
    k.observe (moved x U) z = k.observe U (z-x) := by
  unfold observe
  rw [← integral_sub_right_eq_self (fun y => k.f (z-x-y) • U y) x]
  apply integral_congr_ae
  filter_upwards [moved_ae x U] with y e
  rw [e,show z-x-(y-x) = z-y by abel]

theorem moved_blend (k : Kernel) (x : Space) (U : State) :
    moved x (k.blend U) = k.blend (moved x U) := by
  apply Lp.ext
  filter_upwards [moved_ae x (k.blend U),k.blend_observe (moved x U),
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae
      (k.blend_observe U)] with z a b c
  rw [a,b,moved_observe]
  exact c

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
