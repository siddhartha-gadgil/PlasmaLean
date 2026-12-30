/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicDerivative

/-! # Reading individual components of a homogeneous collision cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


open Rel.Kernel.Local.Reaction (species_ae all_species_ae)

variable (i : Fin 6)

abbrev One := Lp ℝ 1 (volume : Measure Space)

theorem slotInt (u : Cell) : Integrable (fun x => u (i,x)) volume :=
  Measure.ae_count_iff.mp (L1.integrable_coeFn u).prod_right_ae i

def slice (u : Cell) : One := (slotInt i u).toL1 _

theorem slice_ae (u : Cell) : ⇑(slice i u) =ᵐ[volume] fun p => u (i,p) :=
  Integrable.coeFn_toL1 _

theorem slice_size (u : Cell) : ‖slice i u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm]
  have e := (L1.integrable_coeFn u).norm
  rw [integral_prod _ e,integral_count]
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => ∫ x, ‖u (j,x)‖) (fun j _ => integral_nonneg fun x => norm_nonneg _)
    (Finset.mem_univ i))
  exact (integral_congr_ae ((slice_ae i u).mono fun _ h => congrArg norm h)).le

def slot : Cell →L[ℝ] One :=
  LinearMap.mkContinuous
    { toFun := slice i
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [slice_ae i (u+v),slice_ae i u,slice_ae i v,
          species_ae (Lp.coeFn_add u v) i,Lp.coeFn_add (slice i u) (slice i v)] with x e l r a b
        rw [e,b,Pi.add_apply,l,r,a,Pi.add_apply]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [slice_ae i (c • u),slice_ae i u,species_ae (Lp.coeFn_smul c u) i,
          Lp.coeFn_smul c (slice i u)] with x e d a b
        rw [RingHom.id_apply,e,b,Pi.smul_apply,d,a,Pi.smul_apply] }
    1 (slice_size i)

theorem slot_ae (u : Cell) : ⇑(slot i u) =ᵐ[volume] fun p => u (i,p) := slice_ae i u

variable {K : Set Space} (k : MeasurableSet K)

def localize : One →L[ℝ] Lp ℝ 1 (volume.comap (Subtype.val : K → Space)) :=
  ((Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_subtypeVal k)).toContinuousLinearMap).comp
    (LpToLpRestrictCLM Space ℝ ℝ volume 1 K)

theorem localize_ae (u : One) :
    ⇑(localize k u) =ᵐ[volume.comap (Subtype.val : K → Space)] fun p => u p.val := by
  have h := measurePreserving_subtypeVal (μa:=volume) k
  exact (Lp.coeFn_compMeasurePreserving (LpToLpRestrictCLM Space ℝ ℝ volume 1 K u) h).trans
    (h.quasiMeasurePreserving.ae (LpToLpRestrictCLM_coeFn ℝ K u))

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
