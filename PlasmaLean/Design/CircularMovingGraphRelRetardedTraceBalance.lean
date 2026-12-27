/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceTime

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

theorem Entropy.term_bound (b : Entropy) (y v : Total) (w : Test φ)
    (t : ℝ) (pos : ∀ z, 0 ≤ eval φ t z) :
    moment φ t (b.term y v) ≤ (b.C:ℝ) * moment φ t
      (lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0) v) := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_mono_ae (w.weighted _ _) ((w.weighted _ _).const_mul _)
  filter_upwards [b.term_ae y v,lipschitzWith_one_norm.coeFn_compLp
    (norm_zero : ‖(0:ℝ)‖ = 0) v] with z d e
  rw [d,e,Function.comp_apply,← mul_assoc (b.C:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (pos z)
  exact (le_abs_self _).trans ((norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (b.bound _) (norm_nonneg _)))

theorem deviation_balance (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (b : Entropy) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ t ∈ Ioo 0 T, ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) :
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => b.lift (f v - d v)
    let Z := fun v => lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0)
      (residual a h δ f d l v)
    moment φ T (Y T) ≤ moment φ 0 (Y 0) +
      ∫ v in (0:ℝ)..T, (b.C:ℝ) * moment φ v (Z v) +
        moment (stream m q (E k p u) (B k p D u) φ) v (Y v) := by
  intro d l Y Z
  have x : Test φ := ⟨fun i => (w i).continuous,j⟩
  have cf := r.evolution.equation.cont
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy : Continuous Y := (b.lip.continuous_compLp b.zero).comp (cf.sub cd)
  have ca : Continuous (fun v => a.spatial v (f v)) :=
    (RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T).along cf
  have cr : Continuous (residual a h δ f d l) :=
    ((ca.sub (cf.const_smul ρ)).add (((multi h δ).generator 1 δ).continuous.comp cd)).sub cl
  have cz : Continuous Z :=
    (lipschitzWith_one_norm.continuous_compLp (norm_zero : ‖(0:ℝ)‖ = 0)).comp cr
  refine rate_integrate p (x.continuous_moment cy)
    (((x.continuous_moment cz).const_mul (b.C:ℝ)).add
      ((stream_test m q (E k p u) (B k p D u) w j pm).continuous_moment cy)) ?_
  intro t ht
  obtain ⟨v,i,g⟩ := r.deviation_rate b pd c s w j ht (pos t ht) (rad t ht)
  exact ⟨v,i,g.trans (add_le_add (b.term_bound _ _ x _ (pos t ht)) le_rfl)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
