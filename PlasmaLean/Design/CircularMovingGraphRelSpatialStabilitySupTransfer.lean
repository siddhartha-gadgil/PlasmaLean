/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupReaction

/-! # A whole-cell supremum estimate including controller feedback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

namespace Supremum

open Rel.Kernel Rel.Kernel.Local
variable {P : Parameters} {u v : Cell} {δ L C : ℝ}


open Rel.Transfer

private theorem transfer (a : Block) : Stable (fun _ : ℝ => a.raw (p:=1)) := by
  intro M L _
  obtain ⟨C,h⟩ := a.count_lip (p:=1) (Or.inl rfl)
  let V := Species.μ.real (allSlots L)
  have g : 0 ≤ V := measureReal_nonneg
  have b : 0 ≤ a.H := (a.birth_range (0,0)).1.trans (a.birth_range (0,0)).2
  refine ⟨C*V*a.H+1,by positivity,?_⟩
  intro u v δ _ _ _ m n p j
  have l : |a.count u-a.count v| ≤ C*V*δ := by
    rw [← Real.norm_eq_abs,mul_assoc]
    exact (h.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (j.one m n) (NNReal.coe_nonneg _))
  filter_upwards [j,Lp.coeFn_sub (a.count u • a.profile 1) (a.loss u),
    Lp.coeFn_sub (a.count v • a.profile 1) (a.loss v),
    Lp.coeFn_smul (a.count u) (a.profile 1),Lp.coeFn_smul (a.count v) (a.profile 1),
    a.loss_eq u,a.loss_eq v,a.profile_eq 1,clip_ae a.M u,clip_ae a.M v]
    with y t i k e w q r d z x
  have f : |Mild.bound a.M (u y) - Mild.bound a.M (v y)| ≤ δ := by
    simpa only [Real.norm_eq_abs,NNReal.coe_one,one_mul] using
      ((bound_lip a.M).norm_sub_le (u y) (v y)).trans (by simpa using t)
  rw [Block.raw,Block.raw,i,k,Pi.sub_apply,Pi.sub_apply,e,w,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,d,q,r,Block.take,Block.take,z,x,Function.comp_apply,Function.comp_apply,
    sub_sub_sub_comm,← sub_mul,← mul_sub]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (a.birth_range y).1,abs_of_nonneg (a.mask_range y).1]
  linarith only [mul_le_mul l (a.birth_range y).2 (a.birth_range y).1 (by positivity),
    mul_le_mul (a.mask_range y).2 f (abs_nonneg _) zero_le_one]

theorem controller {a : Block} (r : Rate a 1) : Stable r.gain :=
  (scalar r.max).add ((transfer a).activate (fun _ => a.raw_zero)
    (r:=r.val) (D:=r.max) r.bound r.lip)

/-- The physical gain, including all four collision outlets and
three feedback terms, is uniformly Lipschitz in the essential
supremum on each fixed box. No angular scale enters this constant. -/
theorem combined_stable (s : Sensors) (b : Calibrated) (P : Parameters) :
    Stable (combined P (s.theta b) (s.gain b P)) :=
  (reaction_stable P (s.theta b)).add ((controller (s.alphaRate b)).add
    ((controller (s.coldRate b P)).add (controller (s.hotRate b))))

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
