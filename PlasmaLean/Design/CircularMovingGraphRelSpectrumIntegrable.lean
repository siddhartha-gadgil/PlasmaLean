/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumFubini

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Average (Spacetime jumps)
variable {b : Spacetime → ℝ} {ψ : Space → ℝ}

def phaseForce (m q : ℝ) (D B : Flight.Field) (z : XP) :=
  (Flight.force m q D B z.1.fst (z.1.snd,z.2)).2

def streamWeight (m q : ℝ) (D B : Flight.Field) (b : Spacetime → ℝ) (ψ : Space → ℝ) (z : XP) :=
  b z.1 * fderiv ℝ ψ z.2 (phaseForce m q D B z) +
    ψ z.2 * fderiv ℝ b z.1 (Average.drift m z.2)

theorem product_int {F : XP → ℝ} (i : Integrable F volume)
    (c : Continuous b) (d : Continuous ψ) (kb : HasCompactSupport b) (kp : HasCompactSupport ψ) :
    Integrable (fun z => F z * (b z.1 * ψ z.2)) volume := by
  obtain ⟨C,u⟩ := kb.exists_bound_of_continuous c
  obtain ⟨K,v⟩ := kp.exists_bound_of_continuous d
  apply i.mul_bdd ((c.comp continuous_fst).mul (d.comp continuous_snd)).aestronglyMeasurable
    (c:=C*K)
  filter_upwards with z
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (u _) (v _) (norm_nonneg _) ((norm_nonneg _).trans (u z.1))

theorem jumps_int {F : XP → ℝ} (i : Integrable F volume)
    (c : Continuous b) (d : Continuous ψ) (kb : HasCompactSupport b) (kp : HasCompactSupport ψ)
    {rate : ℝ → ℝ} (h : Measurable rate) (δ : ℝ) :
    Integrable (fun z => F z * (b z.1 * jumps rate δ ψ z.2)) volume := by
  obtain ⟨C,u⟩ := kb.exists_bound_of_continuous c
  obtain ⟨K,v⟩ := kp.exists_bound_of_continuous d
  let J := fun k (z : XP) => F z * (b z.1 * ψ (radialTurn (RelJump.angle rate δ) k z.2))
  have j (k) : Integrable (J k) volume := by
    have g := (radialTurn_preserving (measurable_angle h δ) k).measurable
    apply i.mul_bdd ((c.measurable.comp measurable_fst).mul
      (d.measurable.comp (g.comp measurable_snd))).aestronglyMeasurable (c:=C*K)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (u _) (v _) (norm_nonneg _) ((norm_nonneg _).trans (u z.1))
  apply ((((integrable_finsetSum _ (fun k (_ : k ∈ Finset.univ) => j k)).div_const 6).sub
    (product_int i c d kb kp)).div_const δ).congr
  filter_upwards with z
  simp only [J,← Finset.mul_sum,radialTurn,RelJump.angle,jumps,Pi.sub_apply]
  ring

theorem stream_int {F : XP → ℝ} (i : Integrable F volume) {m : ℝ} (pm : 0 < m)
    (q : ℝ) (D B : Flight.Field) (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (kb : HasCompactSupport b) (kp : HasCompactSupport ψ) :
    Integrable (fun z => F z * streamWeight m q D B b ψ z) volume := by
  let S := streamWeight m q D B b ψ
  have loc : Continuous (fun z : XP => (z.1.fst,z.1.snd)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.comp continuous_fst
  have v := (Average.continuous_V pm).comp (continuous_snd (X:=Spacetime))
  have a : Continuous (phaseForce m q D B) := ((D.cont.comp loc).add
    (continuous_cross.comp (v.prodMk (B.cont.comp loc)))).const_smul q
  have l : Continuous (fun z : XP => Average.drift m z.2) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous.comp
      (continuous_const.prodMk v)
  have t : Continuous S := ((c.continuous.comp continuous_fst).mul
    (((d.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply a)).add
    ((d.continuous.comp continuous_snd).mul
      (((c.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply l))
  have s : HasCompactSupport S := by
    apply HasCompactSupport.of_support_subset_isCompact (kb.isCompact.prod kp.isCompact)
    intro z hz
    have off {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {u : α → ℝ}
        {x : α} (e : x ∉ tsupport u) : fderiv ℝ u x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => e (tsupport_fderiv_subset ℝ h))
    constructor <;> by_contra e <;>
      exact hz (by simp [S,streamWeight,image_eq_zero_of_notMem_tsupport e,off e])
  obtain ⟨C,h⟩ := s.exists_bound_of_continuous t
  exact i.mul_bdd t.aestronglyMeasurable (ae_of_all _ h)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
