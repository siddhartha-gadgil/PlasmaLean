/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundNested

/-! # A fixed radial schedule at every sufficiently large size -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross

variable {X Y A O E B W : Set Space} {U : ℝ → Set Space} {q : Space} {R L : ℝ}

open GraphMetric.Dilation

theorem scale_ball (pl : 0 < L) (q : Space) (R : ℝ) :
    Dilation.back L ⁻¹' ball q R = ball (L • q) (L*R) := by
  ext x
  rw [mem_preimage,mem_ball,mem_ball,← mul_lt_mul_iff_right₀ pl,←
    Real.norm_of_nonneg pl.le,← dist_smul₀,Real.norm_of_nonneg pl.le,Dilation.back,smul_inv_smul₀ pl.ne']

theorem observations (m : Markers X Y A) (pr : 0 < R) (br : ball q R ⊆ X)
    (bv : volume.real (ball q R) < volume.real X)
    (a : Regular A) (o : Regular O) (ao : A ⊆ O)
    (ma : volume.real A < volume.real O) (w : IsOpen W) (sub : closure O ⊆ W) :
    ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
      ∀ᶠ L : ℝ in atTop, ∃ E U, Observes A O W B lo hi L E U ∧
        Anchors ((fun z : Space => L • z) '' X) ((fun z : Space => L • z) '' Y)
          (Dilation.back L ⁻¹' A) E U ∧ RoundCuts (L • q) (L*R) E U := by
  obtain ⟨px,xy,ya⟩ := m.growth a
  have pa := (px.trans xy).trans ya
  obtain ⟨_,_,_,lo,hi,p,l,obs⟩ := Cuts.observations a o ao pa ma w sub
  obtain ⟨B,b,ba,pb,yb,_⟩ := m.buffer a pa
  refine ⟨B,b,ba,lo,hi,p,l,?_⟩
  filter_upwards [obs,eventually_ge_atTop (1:ℝ)] with L ok h
  obtain ⟨E,U,n⟩ := ok
  have pl := zero_lt_one.trans_le h
  have lp := pow_pos pl 3
  obtain ⟨V,c,j,r⟩ := round_nested (q:=L • q) (m.reg₁.scale h) (m.reg₂.scale h)
    n.cuts.reg_A n.cuts.reg_O n.cuts.reg_E (b.scale h)
    (preimage_mono (subset_closure.trans m.nested))
    (preimage_mono (subset_closure.trans yb)) (preimage_mono (subset_closure.trans ba))
    (preimage_mono ao) n.cuts.sub_O
    (by rw [volume_scale pl m.reg₁.op.measurableSet]; exact mul_pos lp px)
    (by rw [volume_scale pl m.reg₁.op.measurableSet,volume_scale pl m.reg₂.op.measurableSet]
        exact mul_lt_mul_of_pos_left xy lp)
    (by rw [volume_scale pl m.reg₂.op.measurableSet,volume_scale pl a.op.measurableSet]
        exact mul_lt_mul_of_pos_left ya lp)
    n.cuts.middle n.cuts.outer
    (by rw [volume_scale pl a.op.measurableSet,volume_scale pl b.op.measurableSet,mul_div_assoc]
        exact mul_lt_mul_of_pos_left pb lp)
    (mul_pos pl pr)
    (by rw [← scale_ball pl]; exact preimage_mono br)
    (by rw [← scale_ball pl,volume_scale pl measurableSet_ball,
          volume_scale pl m.reg₁.op.measurableSet]
        exact mul_lt_mul_of_pos_left bv lp)
  refine ⟨E,V,⟨c,n.volume_eq,n.lower,n.upper,n.wall⟩,?_,r⟩
  rwa [scaled_region pl,scaled_region pl]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
