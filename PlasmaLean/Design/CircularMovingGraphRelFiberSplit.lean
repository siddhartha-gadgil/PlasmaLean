/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelFiberBase

/-! # Momentum fibers of the six-species phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
include hp

theorem slice_ae (u : Global p) :
    ∀ᵐ x : Space, ⇑(slice u x) =ᵐ[Species.μ] fun y => u (x,y) := by
  have m := (Lp.stronglyMeasurable u).measurable
  have a : Measurable (fun z => ‖u z‖ₑ ^ p.toReal) := by fun_prop
  have b := (memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp
    (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [lintegral_prod _ a.aemeasurable] at b
  filter_upwards [ae_lt_top a.lintegral_prod_right' b.ne] with x r
  have h : MemLp (fun y => u (x,y)) p Species.μ :=
    (memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr r
  rw [slice,dite_eq_left h]
  exact h.coeFn_toLp

theorem slice_norm (u : Global p) :
    eLpNorm (slice u) p volume = eLpNorm u p ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp (slice_strong hp u).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp (Lp.aestronglyMeasurable u),
    lintegral_prod _ (by have := (Lp.stronglyMeasurable u).measurable; fun_prop)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [slice_ae hp u] with x e
  rw [Lp.eNorm_def,eLpNorm_congr_ae e,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp
      (show AEStronglyMeasurable (fun y => u (x,y)) Species.μ from ((Lp.stronglyMeasurable u).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable),
    ← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ (ENNReal.toReal_pos (nz p) hp).ne',
    ENNReal.rpow_one]

theorem slice_mem (u : Global p) : MemLp (slice u) p volume := by
  rw [MemLp,inhmgELpNorm_eq_eLpNorm Fact.out,slice_norm hp]
  exact (Lp.memLp u).eLpNorm_lt_top

def bundle (u : Global p) : Bundle p := (slice_mem hp u).toLp _

theorem bundle_ae (u : Global p) :
    ∀ᵐ x : Space, ⇑(bundle hp u x) =ᵐ[Species.μ] fun y => u (x,y) := by
  filter_upwards [(slice_mem hp u).coeFn_toLp,slice_ae hp u] with x a b
  rw [bundle,a]
  exact b

def split : Global p →ₗᵢ[ℝ] Bundle p where
  toFun := bundle hp
  map_add' u v := by
    apply Lp.ext
    filter_upwards [bundle_ae hp (u+v),bundle_ae hp u,bundle_ae hp v,
      Lp.coeFn_add (bundle hp u) (bundle hp v),Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v)]
      with x l a b c d
    rw [c,Pi.add_apply]
    apply Lp.ext
    exact l.trans (EventuallyEq.trans d ((a.add b).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [bundle_ae hp (c • u),bundle_ae hp u,
      Lp.coeFn_smul c (bundle hp u),Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)]
      with x l a b d
    rw [RingHom.id_apply,b,Pi.smul_apply]
    apply Lp.ext
    filter_upwards [l,a,d,Lp.coeFn_smul c (bundle hp u x)] with y i j k r
    rw [i,k,r,Pi.smul_apply,Pi.smul_apply,j]
  norm_map' u := by
    change ‖bundle hp u‖ = ‖u‖
    rw [← toReal_eNorm,← toReal_eNorm, Lp.eNorm_def,Lp.eNorm_def,bundle,
      eLpNorm_congr_ae (slice_mem hp u).coeFn_toLp,slice_norm hp]

end PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
