/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceSquare

/-! # Quadratic source cost for local relative entropy -/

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
namespace Discrepancy.Exterior

theorem capped_bound (A : ℝ≥0) (x : ℝ) :
    0 ≤ (Entropy.quadratic A).val x ∧ (Entropy.quadratic A).val x ≤ x^2 := by
  let b := Entropy.quadratic A
  let u := max (-A:ℝ) (min A x)
  have hu : |u| ≤ A := abs_le.mpr
    ⟨le_max_left _ _,max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
  have t := b.tangent x u
  rw [show b.grad x = 2*u by rfl,Entropy.quadratic_val A u hu] at t
  have v := b.tangent 0 x
  rw [b.zero,show b.grad 0 = 0 by
    change 2 * max (-A:ℝ) (min A 0) = 0
    rw [min_eq_right A.coe_nonneg,max_eq_right (neg_nonpos.mpr A.coe_nonneg),mul_zero]] at v
  change 0 ≤ b.val x ∧ b.val x ≤ x^2
  constructor <;> nlinarith [sq_nonneg (x-u)]

theorem source_cost (A : ℝ≥0) (x y : ℝ) (h : |x| ≤ A) :
    (Entropy.quadratic A).grad x * y ≤
      (Entropy.quadratic A).val x + (Entropy.quadratic A).val y := by
  have t := (Entropy.quadratic A).tangent x y
  rw [Entropy.quadratic_val A x h] at t ⊢
  have g : (Entropy.quadratic A).grad x = 2*x := by
    change 2 * max (-A:ℝ) (min A x) = 2*x
    rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  rw [g] at t ⊢
  linarith

theorem source_bound (A : ℝ≥0) (y v : Total) (w : Test φ)
    (t : ℝ) (pos : ∀ z, 0 ≤ eval φ t z) (bound : ∀ᵐ z ∂ν, |y z| ≤ A) :
    let b := Entropy.quadratic A
    moment φ t (b.term y v) ≤ moment φ t (b.lift y) + moment φ t (b.lift v) := by
  intro b
  unfold moment
  rw [← integral_add (w.weighted _ _) (w.weighted _ _)]
  apply integral_mono_ae (w.weighted _ _) ((w.weighted _ _).add (w.weighted _ _))
  filter_upwards [b.term_ae y v,b.lift_ae y,b.lift_ae v,bound] with z d a c e
  simp only [Pi.add_apply,d,a,c,← add_mul]
  exact mul_le_mul_of_nonneg_right (source_cost A _ _ e) (pos z)

theorem sharper (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ eval φ t z)
    (rad : ∀ t ∈ Ioo 0 T, ∀ i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q))
    (A : ℝ≥0) (bd : ∀ t ∈ Icc 0 T, ∀ z, M+t*N + |eval χ t z| ≤ A) :
    let b := Entropy.quadratic A
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun t => b.lift (f t - d t)
    let Z := fun t => b.lift (residual a h δ f d l t)
    (∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, Y t z = (f t z - eval χ t z)^2) ∧
    moment φ T (Y T) ≤ moment φ 0 (Y 0) +
      ∫ v in (0:ℝ)..T, moment φ v (Y v) + moment φ v (Z v) +
        moment (stream m q (E k p u) (B k p D u) φ) v (Y v) := by
  intro b d l Y Z
  have u' (t) (ht : t ∈ Icc 0 T) : ∀ᵐ z ∂ν, |(f t-d t : Total) z| ≤ A := by
    filter_upwards [r.evolution.box t ht,Test.density_ae (φ:=χ)
      ⟨fun i => (c i).continuous,s⟩ t,Lp.coeFn_sub (f t) (d t)] with z h1 h2 h3
    change d t z = _ at h2
    rw [h3,Pi.sub_apply,h2]
    refine (abs_sub _ _).trans ((add_le_add ?_ le_rfl).trans (bd t ht z))
    rw [abs_of_nonneg h1.1]; exact h1.2
  constructor
  · intro t ht
    filter_upwards [u' t ht,Test.density_ae (φ:=χ) ⟨fun i => (c i).continuous,s⟩ t,
      Lp.coeFn_sub (f t) (d t),b.lift_ae (f t - d t)] with z h1 h2 h3 h4
    change d t z = _ at h2
    exact h4.trans ((Entropy.quadratic_val A _ h1).trans (by rw [h3,Pi.sub_apply,h2]))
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
    (b.lip.continuous_compLp b.zero).comp cr
  refine rate_integrate p (x.continuous_moment cy)
    (((x.continuous_moment cy).add (x.continuous_moment cz)).add
      ((stream_test m q (E k p u) (B k p D u) w j pm).continuous_moment cy)) ?_
  intro t ht
  obtain ⟨v,i,g⟩ := r.deviation_rate b pd c s w j ht (pos t ht) (rad t ht)
  exact ⟨v,i,g.trans (add_le_add (source_bound A _ _ x _ (pos t ht)
    (u' t (Ioo_subset_Icc_self ht))) le_rfl)⟩
