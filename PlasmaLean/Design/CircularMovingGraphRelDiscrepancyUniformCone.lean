/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyUniformResidual

/-! # Law and source budget on translated cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet Discrepancy.Comparison Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Sample Spatial
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}
theorem shifted_cone (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A T ρ M N : ℝ)
    (c : ∀ i, ContDiff ℝ 2 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {X : Set Space} (cp : IsCompact X)
    {L ε : ℝ} (pe : 0 < ε) (b : Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i))
    {w : Fin 6 → Space → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (kw : ∀ i, HasCompactSupport (w i)) (pw : ∀ i p, 0 ≤ w i p)
    (rw : ∀ i x y, ‖x‖ = ‖y‖ → w i x = w i y)
    (ann : ∀ i z, z ∈ tsupport (w i) → ε ≤ ‖z‖ ∧ ‖z‖ ≤ L)
    {v : ℝ} (sub : ∀ z, mass w z ≠ 0 → ‖speed m z‖ ≤ v)
    {η : ℝ → ℝ} (e : ContDiff ℝ 1 η) (pos : ∀ s, 0 ≤ η s) (zero : η 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a₀ : Space, ∀ {δ P R : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
      {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
      {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total},
      Pulse a h m pm k p D δ R x₀ u₀ u f → 0 < δ →
      (∀ t ∈ Icc 0 T, ∀ y : Space, y-a₀ ∈ X → ‖(E k p u).val t y‖ ≤ A ∧ ‖(B k p D u).val t y‖ ≤ A) →
      ∃ (U : Base → ℝ) (F : Base → Space) (J : Base → ℝ),
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y,
        U (y,t) = (∫ z, |f t (y,z) - eval (offsetTest a₀ χ) t (y,z)| * mass w z ∂Species.μ) * η t) ∧
      ∀ x, (∀ y ∈ closedBall x T, y-a₀ ∈ X) → Lateral.Inputs x T v U F 0 J ∧
        ∀ᵐ z ∂Lateral.cylinder x T, |J z| ≤ C := by
  let K := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm '' (Icc 0 T ×ˢ X)
  have kcp : IsCompact K := (isCompact_Icc.prod cp).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.continuous
  obtain ⟨C,_,res⟩ := shifted_residual pm q A T ρ M N c s kcp pe b h
  have j : Test χ := ⟨fun i => (c i).continuous,s⟩
  obtain ⟨W,hW⟩ := j.bound
  obtain ⟨D₀,pd₀,pr⟩ := projection_bound pm q hw kw A (M+T*N+W) C
  obtain ⟨J₀,bd⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    (e.continuous.norm.add (e.continuous_deriv le_rfl).norm).continuousOn
  refine ⟨D₀ * |J₀|,by positivity,?_⟩
  intro a₀ δ P R G a k p D x₀ u₀ u f r pd fields
  have c1 i := (c i).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  obtain ⟨l,eq⟩ := r.kato_localized pd (offset_smooth a₀ c1) (offset_test a₀ j).supp hw kw pw rw
  obtain ⟨U,F,J,_,mj,project,law⟩ := l.inputs pm pw
    (fun t _ => (eq t).mono fun z hz => hz.symm ▸ abs_nonneg _) sub
  refine ⟨_,_,_,?_,fun x hx => ⟨Spatial.ramp (law x) e pos zero,?_⟩⟩
  · filter_upwards [project] with t gt
    filter_upwards [gt,Measure.ae_ae_of_ae_prod (eq t)] with y gy ey
    rw [gy.value]
    congr 1
    apply integral_congr_ae
    filter_upwards [ey] with z hz
    exact congrArg (· * mass w z) hz
  have mg := (mj.mul (e.continuous.measurable.comp measurable_snd)).add
    ((law x).density.mul ((e.continuous_deriv le_rfl).measurable.comp measurable_snd))
  have u1 : ∀ᵐ z ∂Lateral.cylinder x T, z.1-a₀ ∈ X →
      |J z * η z.2 + U z * deriv η z.2| ≤ D₀ * |J₀| := by
    refine roll_ae ((cp.measurableSet.preimage (measurable_fst.sub (measurable_const (a:=a₀)))).compl.union
      (measurableSet_le mg.norm (measurable_const (a:=D₀ * |J₀|))) |>.congr ?_) ?_
    · ext z
      simp [imp_iff_not_or,Real.norm_eq_abs]
    filter_upwards [project,ae_restrict_mem measurableSet_Ioc] with t gt ht
    have it := Ioc_subset_Icc_self ht
    filter_upwards [gt,Measure.ae_ae_of_ae_prod (eq t),
      Measure.ae_ae_of_ae_prod (res a₀ r pd t it),
      Measure.ae_ae_of_ae_prod (r.evolution.box t it),
      Measure.ae_ae_of_ae_prod (absolute_ae (residual a h δ f (offset_test a₀ j).density
        (stream_test m q (E k p u) (B k p D u) (offset_smooth a₀ c1) (offset_test a₀ j).supp pm).density t))] with y gy ey ry fy ay
    intro hy
    obtain ⟨ed,eh⟩ := fields t it y hy
    have hxy : WithLp.toLp 2 (t,y-a₀) ∈ K := ⟨(t,y-a₀),⟨it,hy⟩,rfl⟩
    have jj := pr gy ed eh
    have uu : |U (y,t)| ≤ D₀ ∧ |J (y,t)| ≤ D₀ := by
      apply jj
      filter_upwards [ey,ry,fy,ay] with z ez rz fz az
      intro hz
      obtain ⟨lo,hi⟩ := ann z.1 z.2 hz
      unfold Spatial.slice
      rw [ez,az,abs_abs,abs_abs]
      refine ⟨(abs_sub _ _).trans (add_le_add ?_ ?_),rz hxy ed eh lo hi⟩
      · rw [abs_of_nonneg fz.1]
        exact fz.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right it.2 a.safe.growth))
      simpa only [Complex.norm_real,Real.norm_eq_abs] using! hW t (y-a₀,z)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right uu.2 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right uu.1 (abs_nonneg _))).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (((le_abs_self (‖η t‖ + ‖deriv η t‖))).trans
      ((bd t it).trans (le_abs_self _))) pd₀
  have m0 : ∀ᵐ z ∂Lateral.cylinder x T, z.1 ∈ closedBall x T := by
    unfold Lateral.cylinder
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_closedBall.prod measurableSet_Ioc)).mono fun _ hz => hz.1
  filter_upwards [u1,m0] with z zz hz
  exact zz (hx _ hz)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Uniform
