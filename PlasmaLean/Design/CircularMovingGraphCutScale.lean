/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutChain

/-! # Dilating sharp measurements and clearance -/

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


open Metric GraphMetric.Dilation
variable {L : ℝ} {A O E B : Set Space} {U : ℝ → Set Space}

theorem thickening_scale (pl : 0 < L) (A : Set Space) (d : ℝ) :
    thickening (L*d) (Dilation.back L ⁻¹' A) = Dilation.back L ⁻¹' thickening d A := by
  have eq (x y : Space) : dist (Dilation.back L x) (Dilation.back L y) = L⁻¹ * dist x y := by
    rw [Dilation.back,Dilation.back,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pl).le]
  ext x
  rw [mem_thickening_iff,mem_preimage,mem_thickening_iff]
  constructor
  · rintro ⟨y,h,g⟩
    exact ⟨Dilation.back L y,h,by rw [eq]; exact (inv_mul_lt_iff₀ pl).mpr g⟩
  rintro ⟨y,h,g⟩
  have c : Dilation.back L (L • y) = y := inv_smul_smul₀ pl.ne' _
  refine ⟨L • y,show Dilation.back L (L • y) ∈ A by rwa [c],?_⟩
  rw [← inv_mul_lt_iff₀ pl,← eq,c]
  exact g

theorem frontier_scale (pl : 0 < L) (A : Set Space) :
    frontier (Dilation.back L ⁻¹' A) = Dilation.back L ⁻¹' frontier A := by
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero L pl.ne'
  rw [← scaled_region pl,← scaled_region pl]
  exact (e.image_frontier A).symm

theorem closure_scale (pl : 0 < L) (A : Set Space) :
    closure (Dilation.back L ⁻¹' A) = Dilation.back L ⁻¹' closure A := by
  let e : Space ≃ₜ Space := Homeomorph.smulOfNeZero L pl.ne'
  rw [← scaled_region pl,← scaled_region pl]
  exact (e.image_closure A).symm

theorem Regular.scale (a : Regular A) (h : 1 ≤ L) : Regular (Dilation.back L ⁻¹' A) := by
  have pl : 0 < L := zero_lt_one.trans_le h
  obtain ⟨C,pc,hc⟩ := a.layer
  have bd : Bornology.IsBounded (Dilation.back L ⁻¹' A) := by
    rw [← scaled_region pl]
    exact (a.bd.isCompact_closure.image
      (by fun_prop : Continuous (fun x : Space => L • x))).isBounded.subset (image_mono subset_closure)
  refine ⟨a.op.preimage (by unfold Dilation.back; fun_prop),bd,L^2*C,by positivity,?_⟩
  intro t ht
  have lt : t/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos ht.1 pl,(div_le_one pl).mpr (ht.2.trans h)⟩
  have eq := thickening_scale pl (frontier A) (t/L)
  rw [mul_div_cancel₀ _ pl.ne'] at eq
  rw [frontier_scale pl,eq]
  have fin := a.bd.closure.thickening (δ := t/L)
  have b := (fin.subset (by
    intro y hy
    obtain ⟨x,hx,dx⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨x,frontier_subset_closure hx,dx⟩ :
      thickening (t/L) (frontier A) ⊆ thickening (t/L) (closure A)))
  have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc _ lt)
  rw [ENNReal.toReal_ofReal (mul_pos pc lt.1).le] at le
  have hz := (b.isCompact_closure.image
    (by fun_prop : Continuous (fun x : Space => L • x))).isBounded.subset (image_mono subset_closure)
  rw [scaled_region pl] at hz
  rw [← ENNReal.ofReal_toReal hz.measure_lt_top.ne]
  apply ENNReal.ofReal_le_ofReal
  change volume.real _ ≤ _
  rw [volume_scale pl isOpen_thickening.measurableSet]
  refine le_trans (mul_le_mul_of_nonneg_left le (pow_nonneg pl.le 3)) ?_
  field_simp

  exact le_rfl

def increment (L : ℝ) := L ^ (-(1/3) : ℝ)

theorem increment_mem (h : 1 ≤ L) : increment L ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _,
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)⟩

theorem thickness (pl : 0 < L) (c : ℝ) :
    c * L ^ (2/3:ℝ) = L*(c*increment L) := by
  rw [increment,show (2/3:ℝ) = 1 + -(1/3) by norm_num,Real.rpow_add pl,Real.rpow_one]
  ring

/-- B is chosen once before dilation, and so are the two thickness constants. -/
structure Observes (A O W B : Set Space) (c C L : ℝ) (E : Set Space) (U : ℝ → Set Space) :
    Prop where
  cuts : Nested (Dilation.back L ⁻¹' A) (Dilation.back L ⁻¹' O) E
    (Dilation.back L ⁻¹' B) U
  volume_eq : volume.real E = volume.real (Dilation.back L ⁻¹' O)*(1+increment L)
  lower : thickening (c * L^(2/3:ℝ)) (Dilation.back L ⁻¹' O) ⊆ E
  upper : closure E ⊆ thickening (C * L^(2/3:ℝ)) (Dilation.back L ⁻¹' O)
  wall : closure E ⊆ Dilation.back L ⁻¹' W

variable {W : Set Space}

theorem observations (a : Regular A) (o : Regular O) (ao : A ⊆ O)
    (pa : 0 < volume.real A) (ma : volume.real A < volume.real O)
    (w : IsOpen W) (sub : closure O ⊆ W) :
    ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ c C : ℝ, 0 < c ∧ c < C ∧
      ∀ᶠ L : ℝ in atTop, ∃ E U, Observes A O W B c C L E U := by
  obtain ⟨B,b,s,pb⟩ := half_buffer a pa
  obtain ⟨c,C,pc,cc,ok⟩ := collar o (pa.trans ma)
  obtain ⟨δ,pd,d⟩ := o.bd.isCompact_closure.exists_cthickening_subset_open w sub
  refine ⟨B,b,s,c,C,pc,cc,?_⟩
  have lim : Tendsto (fun L => C * increment L) atTop (𝓝 0) := by
    simpa only [increment,mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul C
  filter_upwards [eventually_ge_atTop 1,lim.eventually (gt_mem_nhds pd)] with L hL ht
  have pl := zero_lt_one.trans_le hL
  obtain ⟨E,e,lo,hi,v⟩ := ok _ (increment_mem hL)
  have oe : O ⊆ E := (self_subset_cthickening _).trans lo
  have ev : volume.real O < volume.real E := by
    rw [v]
    exact lt_mul_of_one_lt_right (pa.trans ma) (lt_add_of_pos_right _ (increment_mem hL).1)
  have lp := pow_pos pl 3
  obtain ⟨U,n⟩ := nested (a.scale hL) (o.scale hL) (e.scale hL) (b.scale hL)
    (preimage_mono (subset_closure.trans s)) (preimage_mono ao) (preimage_mono oe)
    (by rw [volume_scale pl a.op.measurableSet]; exact mul_pos lp pa)
    (by rw [volume_scale pl a.op.measurableSet,volume_scale pl o.op.measurableSet]
        exact mul_lt_mul_of_pos_left ma lp)
    (by rw [volume_scale pl o.op.measurableSet,volume_scale pl e.op.measurableSet]
        exact mul_lt_mul_of_pos_left ev lp)
    (by rw [volume_scale pl a.op.measurableSet,volume_scale pl b.op.measurableSet,mul_div_assoc]
        exact mul_lt_mul_of_pos_left pb lp)
  refine ⟨_,U,n,?_,?_,?_,?_⟩
  · rw [volume_scale pl e.op.measurableSet,volume_scale pl o.op.measurableSet,v,mul_assoc]
  · rw [thickness pl,thickening_scale pl]
    exact preimage_mono ((thickening_subset_cthickening _ _).trans lo)
  · rw [thickness pl,thickening_scale pl,closure_scale pl]
    exact preimage_mono hi
  rw [closure_scale pl]
  apply preimage_mono
  rw [cthickening_closure] at d
  exact hi.trans ((thickening_mono ht.le _).trans ((thickening_subset_cthickening _ _).trans d))

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
