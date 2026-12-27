/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumBounds

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime Channel BoundedBox)
def intensity (D B : Flight.Field) (x : Spacetime) :=
  ‖D.val x.fst x.snd‖ + ‖B.val x.fst x.snd‖

theorem intensity_cont (D B : Flight.Field) : Continuous (intensity D B) := by
  have l := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous
  exact (D.cont.comp l).norm.add (B.cont.comp l).norm

theorem force_square {F A : XP → ℝ} {χ : Spacetime → ℂ} {m P C L K : ℝ}
    (pm : 0 < m) (q : ℝ) (D B : Flight.Field)
    (c : Continuous χ) (kc : HasCompactSupport χ) (bc : ∀ x, ‖χ x‖ ≤ K)
    (bf : BoundedBox χ P C (fun z => F z))
    (e : (∫ x in tsupport χ, (intensity D B x)^2) ≤ L) (l : Fin 3) :
    SquareBound P (((K * C * ‖q‖)^2 * L) * (Average.ν P).real univ)
    (Average.localize χ (fun z => (coefficient F A (phaseForce m q D B) (some (some l)) z : ℂ))) := by
  let f := Average.localize χ (fun z => (coefficient F A
    (phaseForce m q D B) (some (some l)) z : ℂ))
  have loc : Continuous (fun z : XP => (z.1.fst,z.1.snd)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).continuous.comp continuous_fst
  have v := (Average.continuous_V pm).comp (continuous_snd (X:=Spacetime))
  have a : Continuous (phaseForce m q D B) := ((D.cont.comp loc).add
    (continuous_cross.comp (v.prodMk (B.cont.comp loc)))).const_smul q
  have mf : Measurable F := Complex.measurable_re.comp bf.1
  have nf : Measurable f := by
    unfold f Average.localize
    simp only [coefficient]
    fun_prop
  let g := fun z : Spacetime => (K * C * ‖q‖)^2 * (intensity D B z)^2
  have est (z : XP) (h : ‖(F z : ℂ)‖ ≤ C) : ‖f z‖ ≤ K * C * ‖q‖ * intensity D B z.1 := by
    have u : ‖phaseForce m q D B z l‖ ≤ ‖q‖ * intensity D B z.1 := by
      refine (PiLp.norm_apply_le _ _).trans ?_
      unfold phaseForce Flight.force
      dsimp only
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add le_rfl ((norm_cross_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound pm _))))) (norm_nonneg _)
    rw [Complex.norm_real] at h
    simp only [f,Average.localize,coefficient,norm_mul,Complex.norm_real,norm_neg]
    rw [mul_assoc (K*C),mul_assoc K]
    exact mul_le_mul (bc _) (mul_le_mul h u (norm_nonneg _) ((norm_nonneg _).trans h))
      (by positivity) ((norm_nonneg _).trans (bc z.1))

  have ct : Continuous (fun x => K * C * ‖q‖ * intensity D B x) :=
    continuous_const.mul (intensity_cont D B)
  obtain ⟨R,r⟩ := kc.exists_bound_of_continuousOn ct.continuousOn
  have box : BoundedBox χ P R f := ⟨nf,bf.2.mono fun z b h =>
    (est z (b h)).trans ((le_abs_self _).trans (r _ h.1))⟩
  have y := box.global kc (fun w hw => by
    simp [f,Average.localize,image_eq_zero_of_notMem_tsupport hw])
  refine ⟨nf,y.1,y.2.1,?_⟩
  have ig : Integrable ((tsupport χ).indicator g) volume :=
    ((continuous_const.mul ((intensity_cont D B).pow 2)).continuousOn.integrableOn_compact
      kc).integrable_indicator kc.measurableSet
  let : IsFiniteMeasure (Average.ν P) := ⟨by simp [Average.ν]; finiteness⟩
  have s := ig.mul_prod (integrable_const (1:ℝ) (μ:=Average.ν P))
  apply le_trans _ (show (∫ z : XP, (tsupport χ).indicator g z.1 * 1 ∂volume.prod (Average.ν P)) ≤ _
    from ?_)
  · apply integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) s
    filter_upwards [bf.2,Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_closedBall)] with z h hv
    by_cases b : z.1 ∈ tsupport χ
    · rw [indicator_of_mem b,mul_one]
      simpa only [g,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (est z (h ⟨b,hv⟩)) 2
    simp [indicator_of_notMem b,Average.localize,image_eq_zero_of_notMem_tsupport b]
  rw [integral_prod_mul _ (fun _ => (1:ℝ)),integral_indicator kc.measurableSet,integral_const,
    smul_eq_mul,mul_one]
  unfold g
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (sq_nonneg _)) ENNReal.toReal_nonneg

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
