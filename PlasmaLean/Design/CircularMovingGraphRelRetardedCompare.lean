/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceKato
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularAdjoint

/-! # Kato comparison against nonradial spacetime weights -/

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

theorem Entropy.dissipate_general (b : Entropy) (h : ∀ i, Measurable (rate i))
    (pd : 0 < δ) (y z : Total) {φ : Weight} (w : Test φ) (t : ℝ)
    (pos : ∀ u, 0 ≤ eval φ t u)
:
    moment φ t (b.term y (z + (multi h δ).generator 1 δ y)) ≤
      moment φ t (b.term y z) + moment φ t ((multi h δ).generator 1 δ (b.lift y)) := by
  have i := w.weighted t ((multi h δ).generator 1 δ (b.lift y))
  unfold moment
  refine (integral_mono_ae (w.weighted _ _) ((w.weighted t (b.term y z)).add i) ?_).trans_eq ?_
  · filter_upwards [b.jensen h pd y,b.term_ae y z,b.term_ae y (z+(multi h δ).generator 1 δ y),
      Lp.coeFn_add z ((multi h δ).generator 1 δ y)] with u l a e f
    rw [e,f,Pi.add_apply,mul_add,add_mul,Pi.add_apply,a]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right l (pos _))
  simp only [Pi.add_apply]
  rw [integral_add (w.weighted _ _) i]

theorem deviation_rate_general (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (b : Entropy) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (pos : ∀ z, 0 ≤ eval φ t z)
:
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => b.lift (f v - d v)
    ∃ Z : ℝ, HasDerivAt (fun v => moment φ v (Y v)) Z t ∧
      Z ≤ moment φ t (b.term (f t - d t) (residual a h δ f d l t)) +
        moment φ t ((multi h δ).generator 1 δ (Y t)) +
        moment (stream m q (E k p u) (B k p D u) φ) t (Y t) := by
  intro d l Y
  have y := (pull_path (Species.streaming m q pm (E k p u) (B k p D u))
    (gain a h δ) r.evolution.equation ht).sub
    (comparator_path m q pm (E k p u) (B k p D u) c s t)
  have eq : a.gain h δ t (f t) - (ρ+δ⁻¹) • f t - l t =
      residual a h δ f d l t + (multi h δ).generator 1 δ (f t - d t) := by
    rw [a.split,residual,map_sub]
    abel
  simp only [Pi.sub_def,← map_sub] at y
  rw [eq] at y
  have g := b.pulled m q pm (E k p u) (B k p D u) (y:=fun v => f v - d v) y
  refine ⟨_,pulled_probe m q pm (E k p u) (B k p D u) g w j,?_⟩
  exact add_le_add (b.dissipate_general h pd _ _ ⟨fun i => (w i).continuous,j⟩ t pos) le_rfl

theorem deviation_balance_general (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (b : Entropy) (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ eval φ t z)
:
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => b.lift (f v - d v)
    let Z := fun v => lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0)
      (residual a h δ f d l v)
    moment φ T (Y T) ≤ moment φ 0 (Y 0) +
      ∫ v in (0:ℝ)..T, (b.C:ℝ) * moment φ v (Z v) +
        moment φ v ((multi h δ).generator 1 δ (Y v)) +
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
    ((((x.continuous_moment cz).const_mul (b.C:ℝ)).add
      (x.continuous_moment (((multi h δ).generator 1 δ).continuous.comp cy))).add
      ((stream_test m q (E k p u) (B k p D u) w j pm).continuous_moment cy)) ?_
  intro t ht
  obtain ⟨v,i,g⟩ := r.deviation_rate_general b pd c s w j ht (pos t ht)
  exact ⟨v,i,g.trans (add_le_add (add_le_add (b.term_bound _ _ x _ (pos t ht)) le_rfl) le_rfl)⟩

theorem Test.mod_operator (w : Test φ) {y : ℝ → Total} (cy : Continuous y) (p : 0 ≤ T)
    (A : Total →L[ℝ] Total) :
    Tendsto (fun n => ∫ s in (0:ℝ)..T, moment φ s (A ((modE n).lift (y s)))) atTop
      (𝓝 (∫ s in (0:ℝ)..T, moment φ s (A (absolute (y s))))) := by
  obtain ⟨C,b⟩ := w.bound
  simp_rw [intervalIntegral.integral_of_le p]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun n => (w.continuous_moment (A.continuous.comp
      (((modE n).lip.continuous_compLp (modE n).zero).comp cy))).aestronglyMeasurable)
    ?_ ((((cy.norm.const_mul ‖A‖).mul (continuous_const (y:=|C|))).intervalIntegrable
        (μ:=volume) 0 T).1) ?_
  · filter_upwards with n
    filter_upwards with s
    have j := (modE n).lip.norm_compLp_le (modE n).zero (y s)
    rw [show ((modE n).C:ℝ) = 1 by rfl,one_mul] at j
    have e := (A.le_opNorm ((modE n).lift (y s))).trans
      (mul_le_mul_of_nonneg_left j (norm_nonneg A))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (abs_nonneg C))
    rw [L1.norm_eq_integral_norm,← integral_mul_const]
    unfold moment
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn _).norm.mul_const _)
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Complex.norm_real] using (b s z).trans (le_abs_self C)
  filter_upwards with s
  have a := ((probe (w.obs s)).continuous.tendsto _).comp
    ((A.continuous.tendsto _).comp (modE_tendsto (y s)))
  simpa only [Function.comp_def,w.probe_eq,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp a

def jumpWeight (rate : Fin 6 → ℝ → ℝ) (δ : ℝ) (φ : Weight) : Weight :=
  fun i z => AngleTest.operator (fun p => φ i (z.1,z.2.1,p)) z.2.2 (rate i ‖z.2.2‖) δ

theorem Test.jump_moment (w : Test φ) (h : ∀ i, Measurable (rate i))
    (δ : ℝ) (s : ℝ) (y : Total) :
    moment φ s ((multi h δ).generator 1 δ y) = moment (jumpWeight rate δ φ) s y := by
  obtain ⟨C,b⟩ := w.bound
  have a (z) : ‖eval φ s z‖ ≤ C := by simpa only [Complex.norm_real] using b s z
  exact adjoint _ (multi_paired h δ) δ (w.eval_cont s) a y

/-- Nonradial local Kato inequality after angular dissipation. -/
theorem kato_general (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    (w : ∀ i, ContDiff ℝ 1 (φ i)) (j : ∀ i, HasCompactSupport (φ i))
    (pos : ∀ t ∈ Ioo 0 T, ∀ z, 0 ≤ eval φ t z)
:
    let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
    let l := (stream_test m q (E k p u) (B k p D u) c s pm).density
    let Y := fun v => absolute (f v - d v)
    let Z := fun v => absolute (residual a h δ f d l v)
    moment φ T (Y T) ≤ moment φ 0 (Y 0) +
      (∫ v in (0:ℝ)..T, moment φ v (Z v)) +
      (∫ v in (0:ℝ)..T, moment (jumpWeight rate δ φ) v (Y v)) +
      ∫ v in (0:ℝ)..T, moment (stream m q (E k p u) (B k p D u) φ) v (Y v) := by
  intro d l Y Z
  have x : Test φ := ⟨fun i => (w i).continuous,j⟩
  have y := stream_test m q (E k p u) (B k p D u) w j pm
  have cd : Continuous d := Test.density_cont _
  have cl : Continuous l := Test.density_cont _
  have cy := r.evolution.equation.cont.sub cd
  have cz : Continuous Z := absolute_cont.comp (r.residual_cont cd cl)
  simp_rw [← x.jump_moment h]
  refine le_of_tendsto_of_tendsto' (x.mod_moment T (f T - d T))
    ((((x.mod_moment 0 (f 0 - d 0)).add_const _).add
      (x.mod_operator cy p ((multi h δ).generator 1 δ))).add (y.mod_integral cy p)) ?_
  intro n
  have g := r.deviation_balance_general (modE n) pd c s w j pos
  dsimp only at g
  simp only [show ((modE n).C:ℝ) = 1 by rfl,one_mul] at g
  have cm := ((modE n).lip.continuous_compLp (modE n).zero).comp cy
  have cs := x.continuous_moment cz
  have cj := x.continuous_moment (((multi h δ).generator 1 δ).continuous.comp cm)
  erw [intervalIntegral.integral_add ((cs.add cj).intervalIntegrable ..)
    ((y.continuous_moment cm).intervalIntegrable ..),
    intervalIntegral.integral_add (cs.intervalIntegrable ..) (cj.intervalIntegrable ..)] at g
  rw [← add_assoc,← add_assoc] at g
  exact g

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
