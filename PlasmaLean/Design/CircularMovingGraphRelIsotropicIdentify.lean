/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicLinear

/-! # Recovering pointwise scalar laws on every compact momentum set -/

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


variable {A L Y : ℝ → Space → ℝ} {F G : ℝ → One} {T : ℝ}

/-- A scalar loss depending on momentum may be removed separately at each
point. Its coefficient need only be continuous on compact subsets. -/
theorem identify_on {K : Set Space} (k : IsCompact K)
    (ca : Continuous (Function.uncurry A)) (cl : Continuous (Function.uncurry L))
    (cy : Continuous (Function.uncurry Y))
    (dy : ∀ t x, HasDerivAt (fun s => Y s x) (A t x - L t x * Y t x) t)
    (c : Continuous F) (d : ∀ t ∈ Ioo 0 T, HasDerivAt F (G t) t)
    (e : ∀ t ∈ Ioo 0 T, ⇑(G t) =ᵐ[volume] fun x => A t x - L t x * F t x)
    (z : ⇑(F 0) =ᵐ[volume] Y 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ⇑(F t) =ᵐ[volume.restrict K] Y t := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp k
  let m : Measure K := volume.comap (Subtype.val : K → Space)
  have h : MeasurePreserving Subtype.val m (volume.restrict K) :=
    measurePreserving_subtypeVal k.measurableSet
  let _ : IsFiniteMeasure m := ⟨by
    have j := h.measure_preimage (s:=univ) MeasurableSet.univ.nullMeasurableSet
    rw [preimage_univ,Measure.restrict_apply_univ] at j
    rw [j]; exact k.measure_lt_top⟩
  let Z (s : ℝ) : C(K,ℝ) :=
    ⟨fun x => Y s x.val,cy.comp (continuous_const.prodMk continuous_subtypeVal)⟩
  let R (s : ℝ) : C(K,ℝ) :=
    ⟨fun x => A s x.val - L s x.val * Y s x.val,
      (ca.sub (cl.mul cy)).comp (continuous_const.prodMk continuous_subtypeVal)⟩
  have j : Continuous R := ContinuousMap.continuous_of_continuous_uncurry _ <|
    (ca.sub (cl.mul cy)).comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have v : ∀ r, HasDerivAt Z (R r) r :=
    uniform_derivative Z R j (fun x u => dy u x.val)
  let J : C(K,ℝ) →L[ℝ] Lp ℝ 1 m := ContinuousMap.toLp 1 m ℝ
  let C := localize k.measurableSet
  let f := fun s => C (F s) - J (Z s)
  let g := fun s => C (G s) - J (R s)
  have fa (r : ℝ) : ⇑(f r) =ᵐ[m] fun x => F r x.val - Y r x.val := by
    filter_upwards [Lp.coeFn_sub (C (F r)) (J (Z r)),localize_ae k.measurableSet (F r),
      ContinuousMap.coeFn_toLp (𝕜:=ℝ) (p:=1) m (Z r)] with x r₁ r₂ r₃
    dsimp only [f,C,J]
    rw [r₁,Pi.sub_apply,r₂,r₃]
    rfl
  have fc : Continuous f :=
    (C.continuous.comp c).sub (J.continuous.comp (continuous_iff_continuousAt.mpr
      fun r => (v r).continuousAt))
  have fz : f 0 = 0 := by
    apply Lp.ext
    filter_upwards [fa 0,h.quasiMeasurePreserving.ae (ae_restrict_of_ae z),
      Lp.coeFn_zero ℝ 1 m] with x r₁ r₂ r₃
    rw [r₁, r₂, sub_self, r₃]
    rfl
  have df (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt f (g s) s :=
    (C.hasFDerivAt.comp_hasDerivAt s (d s hs)).sub
      (J.hasFDerivAt.comp_hasDerivAt s (v s))
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T) |>.prod k).exists_bound_of_continuousOn
    cl.continuousOn
  have dg (s : ℝ) (hs : s ∈ Ioo 0 T) : ‖g s‖ ≤ B * ‖f s‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [fa s,Lp.coeFn_sub (C (G s)) (J (R s)),localize_ae k.measurableSet (G s),
      ContinuousMap.coeFn_toLp (𝕜:=ℝ) (p:=1) m (R s),
      h.quasiMeasurePreserving.ae (ae_restrict_of_ae (e s hs))] with x r₁ r₂ r₃ r₄ r₅
    unfold g
    rw [r₁,r₂,Pi.sub_apply]
    dsimp only [C,J]
    rw [r₃,r₄,r₅]
    change ‖A s x.val - L s x.val * F s x.val - (A s x.val - L s x.val * Y s x.val)‖ ≤ _
    rw [show A s x.val - L s x.val * F s x.val - (A s x.val - L s x.val * Y s x.val) =
        -(L s x.val * (F s x.val - Y s x.val)) by ring,norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_right (b (s,x.val) ⟨Ioo_subset_Icc_self hs,x.property⟩)
      (norm_nonneg _)
  have w := zero_of_control fc fz df dg t ht
  rw [← h.map_eq]
  apply (MeasurableEmbedding.subtypeVal k.measurableSet).ae_map_iff.mpr
  filter_upwards [fa t,Lp.coeFn_zero ℝ 1 m] with x i j
  rw [w,j] at i
  exact sub_eq_zero.mp i.symm

theorem identify
    (ca : Continuous (Function.uncurry A)) (cl : Continuous (Function.uncurry L))
    (cy : Continuous (Function.uncurry Y))
    (dy : ∀ t x, HasDerivAt (fun s => Y s x) (A t x - L t x * Y t x) t)
    (c : Continuous F) (d : ∀ t ∈ Ioo 0 T, HasDerivAt F (G t) t)
    (e : ∀ t ∈ Ioo 0 T, ⇑(G t) =ᵐ[volume] fun x => A t x - L t x * F t x)
    (z : ⇑(F 0) =ᵐ[volume] Y 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ⇑(F t) =ᵐ[volume] Y t := by
  have h (n : ℕ) : ∀ᵐ x, x ∈ closedBall (0:Space) n → F t x = Y t x :=
    (ae_restrict_iff' measurableSet_closedBall).mp
      (identify_on (isCompact_closedBall _ _) ca cl cy dy c d e z t ht)
  filter_upwards [ae_all_iff.mpr h] with p r
  obtain ⟨n,l⟩ := exists_nat_gt ‖p‖
  exact r n (mem_closedBall_zero_iff.mpr l.le)

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
