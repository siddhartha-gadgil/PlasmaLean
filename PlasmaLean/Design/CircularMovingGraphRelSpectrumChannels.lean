/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumJoint

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Average (Spacetime Channel tests jumps)
def coefficient (F A : XP → ℝ) (Y : XP → Space) (j : Channel) (z : XP) : ℝ :=
  match j with
  | none => -A z
  | some none => -F z
  | some (some l) => -(F z * Y z l)

def rhs (F A : XP → ℝ) (Y : XP → Space) (rate : ℝ → ℝ) (δ : ℝ)
    (b : Spacetime → ℝ) (ψ : Space → ℝ) (j : Channel) (z : XP) :=
  coefficient F A Y j z * (b z.1 * tests rate δ j ψ z.2)

def lhs (m : ℝ) (F : XP → ℝ) (b : Spacetime → ℝ) (ψ : Space → ℝ) (z : XP) :=
  F z * (ψ z.2 * fderiv ℝ b z.1 (Average.drift m z.2))

theorem force_sum (L : Space →L[ℝ] ℝ) (v : Space) :
    ∑ i, v i * L (EuclideanSpace.single i 1) = L v := by
  have e : ∑ i, v i • EuclideanSpace.single i (1:ℝ) = v := by
    ext j
    simp [Pi.single_apply]
  simpa using congrArg L e

theorem rhs_sum (F A : XP → ℝ) (Y : XP → Space) (rate : ℝ → ℝ) (δ : ℝ)
    (b : Spacetime → ℝ) (ψ : Space → ℝ) (z : XP) :
    (∑ j, rhs F A Y rate δ b ψ j z) =
    -(A z * (b z.1 * ψ z.2)) - F z * (b z.1 * jumps rate δ ψ z.2) -
      F z * (b z.1 * fderiv ℝ ψ z.2 (Y z)) := by
  rw [Fintype.sum_option,Fintype.sum_option,← force_sum (fderiv ℝ ψ z.2) (Y z)]
  simp only [rhs,coefficient,tests,Finset.mul_sum]
  have t : ∀ i, -(F z * Y z i) * (b z.1 * fderiv ℝ ψ z.2 (EuclideanSpace.single i 1)) =
      -(F z * (b z.1 * (Y z i * fderiv ℝ ψ z.2 (EuclideanSpace.single i 1)))) := by
    intro i; ring
  simp_rw [t]
  rw [Finset.sum_neg_distrib]
  ring

variable {F A : XP → ℝ} {m : ℝ} {b : Spacetime → ℝ} {ψ : Space → ℝ}

theorem force_coeff (fi : Integrable F volume) (pm : 0 < m) (q : ℝ) (D B : Flight.Field)
    (l : Fin 3) : Integrable (fun z => F z * phaseForce m q D B z l) volume := by
  have loc : Continuous (fun z : XP => (z.1.fst,z.1.snd)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.comp continuous_fst
  have v := (Average.continuous_V pm).comp (continuous_snd (X:=Spacetime))
  have a : Continuous (phaseForce m q D B) := ((D.cont.comp loc).add
    (continuous_cross.comp (v.prodMk (B.cont.comp loc)))).const_smul q
  apply fi.mul_bdd (c:=‖q‖ * (D.bound+B.bound)) (by fun_prop)
  filter_upwards with z
  refine (PiLp.norm_apply_le _ _).trans ?_
  unfold phaseForce Flight.force
  dsimp only
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add (D.size _ _) ?_)
  exact (norm_cross_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (Average.V_bound pm _)).trans (B.size _ _))

theorem rhs_int (fi : Integrable F volume) (ai : Integrable A volume)
    (pm : 0 < m) (q : ℝ) (D B : Flight.Field) {rate : ℝ → ℝ} (h : Measurable rate) (δ : ℝ)
    (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ) (cb : HasCompactSupport b)
    (cp : HasCompactSupport ψ) (j : Channel) :
    Integrable (rhs F A (phaseForce m q D B) rate δ b ψ j) volume := by
  rcases j with _ | (_ | l)
  · exact product_int ai.neg c.continuous d.continuous cb cp
  · exact jumps_int fi.neg c.continuous d.continuous cb cp h δ
  apply product_int (force_coeff fi pm q D B l).neg c.continuous
    ((d.continuous_fderiv one_ne_zero).clm_apply continuous_const) cb
  apply HasCompactSupport.of_support_subset_isCompact cp.isCompact
  intro x hx
  by_contra g
  have u : fderiv ℝ ψ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun e => g (tsupport_fderiv_subset ℝ e))
  exact hx (by simp [u])

theorem lhs_int (fi : Integrable F volume) (pm : 0 < m) (D : Flight.Field)
    (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ) (cb : HasCompactSupport b)
    (cp : HasCompactSupport ψ) : Integrable (lhs m F b ψ) volume := by
  unfold lhs
  simpa [streamWeight,phaseForce,Flight.force] using stream_int fi pm 0 D D c d cb cp

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀ in
theorem KineticPath.real_channels (i : Fin 6)
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (fi : Integrable F volume) (ai : Integrable A volume)
    (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (cb : HasCompactSupport b) (cp : HasCompactSupport ψ) (sub : tsupport b ⊆ slab T) :
    (∫ z, lhs (m i) F b ψ z) =
    ∑ j, ∫ z, rhs F A (phaseForce (m i) (q i) Q₁ Q₂) (rate i) δ b ψ j z := by
  have eq := w₀.joint_real i ri ra fi ai c d cb cp sub
  rw [← integral_finsetSum _ (fun j _ => rhs_int fi ai (pm i) _ _ _ (h i) δ c d cb cp j)]
  apply sub_eq_zero.mp
  rw [← integral_sub (lhs_int fi (pm i) Q₁ c d cb cp)
    (integrable_finsetSum _ (fun j _ => rhs_int fi ai (pm i) _ _ _ (h i) δ c d cb cp j))]
  have la := product_int ai c.continuous d.continuous cb cp
  have lb := jumps_int fi c.continuous d.continuous cb cp (h i) δ
  erw [← integral_add la lb,← integral_add (la.add lb)
    (stream_int fi (pm i) _ _ _ c d cb cp)] at eq
  refine Eq.trans (integral_congr_ae ?_) eq
  filter_upwards with z
  simp only [rhs_sum,lhs,streamWeight,Pi.add_apply]
  ring

end

include r in
theorem real_channels (i : Fin 6)
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (fi : Integrable F volume) (ai : Integrable A volume)
    (c : ContDiff ℝ 1 b) (d : ContDiff ℝ 1 ψ)
    (cb : HasCompactSupport b) (cp : HasCompactSupport ψ) (sub : tsupport b ⊆ slab T) :
    (∫ z, lhs (m i) F b ψ z) =
    ∑ j, ∫ z, rhs F A (phaseForce (m i) (q i) (E k p u) (B k p D u)) (rate i) δ b ψ j z :=
  r.kineticPath.real_channels i ri ra fi ai c d cb cp sub

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
