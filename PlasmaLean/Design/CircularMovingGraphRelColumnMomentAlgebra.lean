/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentBalance

/-! # Splitting the streaming derivative into current, force and transverse terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
variable {q m : Fin 6 → ℝ} {T ρ M N P δ : ℝ} {G : ℝ → Cell → Cell}
open Average (V V_smooth)

variable {m q : Fin 6 → ℝ} {σ t : ℝ} {j : Fin 3} {χ : Space → ℝ}
  (pm : ∀ i, 0 < m i) (h : Mode σ j) (c : ContDiff ℝ 1 χ)
include pm h c

theorem probe_smooth (i : Fin 6) : ContDiff ℝ 1 (probeW m q σ j t χ i) :=
  (c.comp (by fun_prop : ContDiff ℝ 1 (fun z : ℝ × Point => z.2.1 - (σ*(z.1-t)) • axis))).mul
    (((weight_smooth (q:=q) pm h i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp contDiff_snd.snd)

theorem split_stream (D H : Flight.Field) (i : Fin 6) (z : ℝ × Point) :
    stream m q D H (probeW m q σ j t χ) i z =
      forceW m q D H σ j t χ i z + sideW m q σ j t χ i z - gradientW m q σ j t χ i z := by
  let X := fun z : ℝ × Point => z.2.1 - (σ*(z.1-t)) • axis
  let Y := fun z : ℝ × Point => weight m q σ j i z.2.2
  have u := (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ ℝ Point).hasFDerivAt
  have w := ((((ContinuousLinearMap.fst ℝ ℝ Point).hasFDerivAt (x:=z)).sub_const t).const_mul σ).smul_const axis
  have dx := ((c.differentiable (by simp) (X z)).hasFDerivAt.comp z (u.sub w))
  have dy := ((weight_smooth (q:=q) pm h i).differentiable (by simp) z.2.2).hasFDerivAt.comp z
    (pp.hasFDerivAt (x:=z))
  have e := (dx.mul dy).fderiv
  unfold stream
  change fderiv ℝ (fun z => χ (X z) * Y z) z _ = _
  change fderiv ℝ (fun z => χ (X z) * Y z) z = _ at e
  rw [e]
  change χ (X z) * fderiv ℝ (weight m q σ j i) z.2.2
      (Flight.force (m i) (q i) D H z.1 z.2).2 +
    weight m q σ j i z.2.2 * fderiv ℝ χ (X z) (V (m i) z.2.2 - (σ*1) • axis) = _
  unfold forceW sideW gradientW
  simp only [X,mul_one,map_sub,map_smul,smul_eq_mul]
  rw [← weight_mul pm h]
  ring


theorem side_cont (i : Fin 6) : Continuous (sideW m q σ j t χ i) := by
  have v := (V_smooth (pm i)).continuous.comp (continuous_snd.snd :
    Continuous (fun z : ℝ × Point => z.2.2))
  exact (((c.continuous_fderiv one_ne_zero).comp (by fun_prop :
    Continuous (fun z : ℝ × Point => z.2.1 - (σ*(z.1-t)) • axis))).clm_apply
    (v.sub (((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.comp v).smul continuous_const))).mul
    ((weight_smooth pm h i).continuous.comp continuous_snd.snd)

omit h in
theorem gradient_cont (i : Fin 6) : Continuous (gradientW m q σ j t χ i) := by
  have v := (V_smooth (pm i)).continuous.comp (continuous_snd.snd :
    Continuous (fun z : ℝ × Point => z.2.2))
  exact (((c.continuous_fderiv one_ne_zero).comp (by fun_prop :
    Continuous (fun z : ℝ × Point => z.2.1 - (σ*(z.1-t)) • axis))).clm_apply
    continuous_const).mul (continuous_const.mul ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp v))

theorem force_cont (D H : Flight.Field) (i : Fin 6) :
    Continuous (forceW m q D H σ j t χ i) := by
  have v := (V_smooth (pm i)).continuous.comp (continuous_snd.snd :
    Continuous (fun z : ℝ × Point => z.2.2))
  have d := D.cont.comp (show Continuous (fun z : ℝ × Point => (z.1,z.2.1)) by fun_prop)
  have b := H.cont.comp (show Continuous (fun z : ℝ × Point => (z.1,z.2.1)) by fun_prop)
  exact (c.continuous.comp (by fun_prop :
    Continuous (fun z : ℝ × Point => z.2.1 - (σ*(z.1-t)) • axis))).mul
    ((((weight_smooth pm h i).continuous_fderiv (by simp)).comp continuous_snd.snd).clm_apply
      ((d.add (continuous_cross.comp (v.prodMk b))).const_smul (q i)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
