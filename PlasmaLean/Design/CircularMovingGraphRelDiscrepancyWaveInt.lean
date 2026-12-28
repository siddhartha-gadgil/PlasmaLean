/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRayIdentity

/-! # Averaging out the free wave without a characteristic trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}


theorem surface_mass : sphereLaw.real univ = 4 * π := by
  have l := height (coord 0) (by simp [coord]) (f:=fun _ => 1) continuous_const
  have e := congrArg Complex.re l
  simp [integral_const,intervalIntegral.integral_const,Complex.real_smul] at e
  simp
  linarith

theorem wave_cont (h : ContDiff ℝ ∞ k) (t : ℝ) :
    Continuous (fun z : Ray × Spacetime => waveError k z.2.snd (t-z.2.fst) z.1) := by
  have m : ContDiff ℝ ∞ (fderiv ℝ k) := h.fderiv_right (by simp)
  have n := m.continuous_fderiv (by simp)
  have j := m.continuous
  simp only [waveError,second k h]
  fun_prop

theorem wave_int (c : IsCompact D) (ix : Integrable X (tube t D))
    (h : ContDiff ℝ ∞ k) (e : Space) :
    Integrable (fun z : Ray × Spacetime =>
      waveError k z.2.snd (t-z.2.fst) z.1 * ⟪X z.2,e⟫) (sphereLaw.prod (tube t D)) := by
  obtain ⟨W,b,l⟩ := Comparison.section_box t c
  obtain ⟨M,m⟩ := ((isCompact_univ (X:=Ray)).prod b).exists_bound_of_continuousOn
    (wave_cont h t).continuousOn
  refine ((ix.inner_const (𝕜:=ℝ) e).comp_snd sphereLaw).bdd_mul
    (wave_cont h t).aestronglyMeasurable (c:=M) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (section_meas t c.measurableSet))] with z hz
  exact m z ⟨mem_univ _,l hz⟩

theorem representation
    (c : IsCompact D) (b : closedBall a (R+t) ⊆ D)
    (ex : Evolution t D X Y J 0 U) (ey : Evolution t D Y (-X) G 0 V)
    (gx : Gauss t D X ρ) (ix : Integrable X (tube t D)) (iy : Integrable Y (tube t D))
    (ij : Integrable J (tube t D)) (ig : Integrable G (tube t D)) (ir : Integrable ρ (tube t D))
    (h : ContDiff ℝ ∞ k) (s : tsupport k ⊆ ball a R) (e : Space) :
    (∫ x, k x * ⟪U x,e⟫) =
      1 / (4 * π) * ∫ w : Ray, ∫ x, source J G ρ e k t w x ∂tube t D ∂sphereLaw := by
  let Z : Ray → Spacetime → ℝ := fun w x => waveError k x.snd (t-x.fst) w * ⟪X x,e⟫
  have j : Integrable (Function.uncurry Z) (sphereLaw.prod (tube t D)) := wave_int c ix h e
  have u (w : Ray) : (∫ x, source J G ρ e k t w x ∂tube t D) =
      (∫ x, k x * ⟪U x,e⟫) - ∫ x, Z w x ∂tube t D := by
    have i : Integrable (Z w) (tube t D) :=
      times c ((wave_cont h t).comp (continuous_const.prodMk continuous_id))
        (ix.inner_const (𝕜:=ℝ) e)
    rw [ray_identity c b ex ey gx ix iy ij ig ir h s w e,
      ← integral_sub (ray_finite c ix iy ij ig ir h w e) i]
    simp [Z]
  have v : (∫ w, ∫ x, Z w x ∂tube t D ∂sphereLaw) = 0 := by
    rw [integral_integral_swap j]
    simp_rw [Z,integral_mul_const,wave_cancel h,zero_mul,integral_zero]
  simp_rw [u]
  erw [integral_sub (integrable_const _) j.integral_prod_left,v,sub_zero,
    integral_const,surface_mass,smul_eq_mul]
  field_simp

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
