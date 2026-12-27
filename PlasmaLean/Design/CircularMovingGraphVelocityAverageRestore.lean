/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageLocal
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Restoring zero momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Average
open Metric
open scoped ENNReal

open scoped ContDiff Topology

open Filter Topology

open FourierTransform
open scoped SchwartzMap

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped FourierTransform




/-- Arbitrarily small oscillation along a further subsequence suffices. -/
private theorem precompact {X : Type} [MetricSpace X] [CompleteSpace X] {f : ℕ → X}
    (small : ∀ ε : ℝ, 0 < ε → ∀ z : ℕ → ℕ, ∃ i j, i < j ∧ dist (f (z j)) (f (z i)) < ε) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g, Tendsto (f ∘ z) atTop (𝓝 g) := by
  have tb : TotallyBounded (range f) := by
    rw [Metric.totallyBounded_iff]
    intro ε pe
    by_contra h
    push Not at h
    have y : ∀ t : Set ℕ, t.Finite → ∃ j, ∀ i ∈ t, ε ≤ dist (f j) (f i) := by
      intro t ht
      obtain ⟨_,⟨j,rfl⟩,b⟩ := Set.not_subset.mp (h _ (ht.image f))
      refine ⟨j,fun i hi => le_of_not_gt fun l => b ?_⟩
      exact mem_iUnion₂.mpr ⟨f i,mem_image_of_mem _ hi,l⟩
    obtain ⟨z,hz⟩ := seq_of_forall_finite_exists y
    obtain ⟨i,j,lt,d⟩ := small ε pe z
    exact d.not_ge (hz j _ (mem_image_of_mem z lt))
  have cp : IsCompact (closure (range f)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨tb.closure,isClosed_closure.isComplete⟩
  obtain ⟨g,_,z,hz,b⟩ := cp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨z,hz,g,b⟩


theorem annulus {φ : Space → ℝ} (c : ContDiff ℝ ∞ φ) (P M : ℝ) {ε : ℝ} (pe : 0 < ε) :
    ∃ ψ : Space → ℝ, ContDiff ℝ ∞ ψ ∧ tsupport ψ ⊆ tsupport φ ∧
      (∃ r : ℝ, 0 < r ∧ ∀ p ∈ tsupport ψ, r ≤ ‖p‖) ∧
      (∫ p, ‖φ p - ψ p‖^2 ∂ν P) * M < ε := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn
    c.continuous.continuousOn
  have t : Tendsto (fun r : ℝ => r^3*volume.real (ball (0 : Space) 1)*C^2*|M|)
      (𝓝[>] 0) (𝓝 0) := by
    have j : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((j.pow 3).mul_const (volume.real (ball (0 : Space) 1))).mul_const (C^2)).mul_const |M|
  obtain ⟨r,pr,hr⟩ := (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧
      r^3*volume.real (ball (0 : Space) 1)*C^2*|M| < ε from
      Eventually.and self_mem_nhdsWithin (t.eventually (gt_mem_nhds pe))).exists
  let d : ContDiffBump (0 : Space) := ⟨r/2,r,by linarith,by linarith⟩
  let ψ := fun p => φ p * (1-d p)
  refine ⟨ψ,c.mul (contDiff_const.sub d.contDiff),tsupport_mul_subset_left,
    ⟨r/2,by linarith,?_⟩,?_⟩
  · intro q hq
    change q ∈ {x : Space | r/2 ≤ ‖x‖}
    refine closure_minimal (s := Function.support ψ) ?_ (isClosed_le continuous_const continuous_norm) hq
    intro p hp
    exact le_of_not_gt fun ht =>
      hp (by simp [ψ,d.one_of_mem_closedBall (x := p) (by simpa [d] using ht.le)])
  · let S := closedBall (0 : Space) r
    have ms : MeasurableSet S := measurableSet_closedBall
    have bound : (∫ p, ‖φ p - ψ p‖^2 ∂ν P) ≤ ∫ p, S.indicator (fun _ => C^2) p := by
      have i := ((continuous_const (y := C^2)).continuousOn.integrableOn_compact
        (μ := (volume : Measure Space)) (isCompact_closedBall (0 : Space) r)).integrable_indicator ms
      refine le_trans ?_ (integral_mono_measure (μ := ν P) Measure.restrict_le_self
        (Eventually.of_forall fun p => indicator_nonneg (fun _ _ => sq_nonneg _) _) i)
      refine integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) i.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
      rw [show φ p - ψ p = φ p * d p by unfold ψ; ring,norm_mul]
      by_cases j : p ∈ S
      · rw [indicator_of_mem j,Real.norm_eq_abs (d p),abs_of_nonneg d.nonneg]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) d.nonneg) ((mul_le_of_le_one_right
          (norm_nonneg _) d.le_one).trans (hC p hp)) _
      · rw [indicator_of_notMem j,d.zero_of_le_dist (show r ≤ dist p 0 from (not_le.mp j).le)]
        simp
    rw [integral_indicator ms,setIntegral_const,smul_eq_mul,
      Measure.addHaar_real_closedBall volume _ pr.le] at bound
    rw [show Module.finrank ℝ Space = 3 by simp [Space]] at bound
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_abs_self M) (integral_nonneg fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_right bound (abs_nonneg _))) hr

variable {P : ℝ} {φ ψ : Space → ℝ} {f : E × Space → ℂ}

private theorem obsL (m : Measurable f) (c : Continuous φ)
    (i : Integrable f (volume.prod (ν P))) (l : MemLp f 2 (volume.prod (ν P))) :
    MemLp (observe P φ f) 2 := by
  obtain ⟨_,b⟩ := (isCompact_closedBall (0 : Space) P).exists_bound_of_continuousOn c.continuousOn
  exact (observe_bound m c b i l).2.1

private theorem normChange (l : MemLp (observe P φ f) 2)
    (m : Measurable f) (c : Continuous φ) (b : Continuous ψ)
    (i : Integrable f (volume.prod (ν P))) (s : MemLp f 2 (volume.prod (ν P))) :
    dist (l.toLp _) ((obsL m b i s).toLp _) ^ 2 ≤
      (∫ p, ‖φ p - ψ p‖^2 ∂ν P) * ∫ w, ‖f w‖^2 ∂volume.prod (ν P) := by
  let g := l.toLp _ - (obsL m b i s).toLp _
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  have j := (memLp_two_iff_integrable_sq_norm s.aestronglyMeasurable).mp s
  rw [integral_prod _ j,← integral_const_mul]
  simp only [real_inner_self_eq_norm_sq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (j.integral_prod_left.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub (l.toLp _) ((obsL m b i s).toLp _),
    l.coeFn_toLp,(obsL m b i s).coeFn_toLp,i.prod_right_ae,j.prod_right_ae] with x hx he hy u v
  rw [hx,Pi.sub_apply,he,hy]
  have eq : observe P φ f x - observe P ψ f x = observe P (φ-ψ) f x := by
    unfold observe mode
    simp only [Pi.sub_apply,sub_smul]
    change IntegrableOn (fun y => f (x,y)) (closedBall (0 : Space) P) at u
    exact (integral_sub (u.continuousOn_smul c.continuousOn (isCompact_closedBall _ _))
      (u.continuousOn_smul b.continuousOn (isCompact_closedBall _ _))).symm
  rw [eq]
  exact observable_cs (c.sub b) ((memLp_two_iff_integrable_sq_norm
    (m.comp (by fun_prop)).aestronglyMeasurable).mpr v)

theorem restore {u : ℕ → E × Space → ℂ} (c : ContDiff ℝ ∞ φ)
    (m : ∀ n, Measurable (u n)) (i : ∀ n, Integrable (u n) (volume.prod (ν P)))
    (l : ∀ n, MemLp (u n) 2 (volume.prod (ν P)))
    {M : ℝ} (bd : ∀ n, (∫ w, ‖u n w‖^2 ∂volume.prod (ν P)) ≤ M)
    (cut : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ tsupport φ →
      ∀ r : ℝ, 0 < r → (∀ p ∈ tsupport ψ, r ≤ ‖p‖) → ∀ z : ℕ → ℕ,
      ∃ a : ℕ → ℕ, StrictMono a ∧ ∃ g : Lp ℂ 2 (volume : Measure E),
        Tendsto (fun n => ∫ x, ‖observe P ψ (u (z (a n))) x - g x‖^2) atTop (𝓝 0)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∃ g : Lp ℂ 2 (volume : Measure E),
        Tendsto (fun n => ∫ x, ‖observe P φ (u (a n)) x - g x‖^2) atTop (𝓝 0) := by
  let F := fun n => (obsL (m n) c.continuous (i n) (l n)).toLp _
  have sq : ∀ ψ : Space → ℝ, ∀ b : Continuous ψ, ∀ g : Lp ℂ 2 (volume : Measure E), ∀ n,
      dist ((obsL (m n) b (i n) (l n)).toLp _) g ^ 2 =
        ∫ x, ‖observe P ψ (u n) x - g x‖^2 := by
    intro ψ b g n
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((obsL (m n) b (i n) (l n)).toLp _) g,
      (obsL (m n) b (i n) (l n)).coeFn_toLp] with x h₁ h₂
    simp only [real_inner_self_eq_norm_sq,h₁,Pi.sub_apply,h₂]
  have pc : ∀ ε : ℝ, 0 < ε → ∀ z : ℕ → ℕ, ∃ p q, p < q ∧ dist (F (z q)) (F (z p)) < ε := by
    intro ε pe z
    obtain ⟨ψ,d,sub,⟨r,pr,away⟩,h⟩ := annulus c P M (by positivity : 0 < (ε/4)^2)
    obtain ⟨a,ha,g,t⟩ := cut ψ d sub r pr away z
    let G := fun n => (obsL (m n) d.continuous (i n) (l n)).toLp _
    have u : ∀ n, dist (F n) (G n) < ε/4 := by
      intro n
      have w := (normChange (obsL (m n) c.continuous (i n) (l n)) (m n) c.continuous d.continuous (i n) (l n)).trans
        (mul_le_mul_of_nonneg_left (bd n) (integral_nonneg fun p => sq_nonneg _))
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (w.trans_lt h)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds
      (by positivity : 0 < (ε/4)^2)))
    have a' : ∀ n ≥ N, dist (F (z (a n))) g < ε/2 := by
      intro n hn
      have y : dist (G (z (a n))) g < ε/4 :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) ((sq ψ d.continuous g _).trans_lt (hN n hn))
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add (u _) y).trans_eq (by ring))
    refine ⟨a N,a (N+1),ha (by omega),?_⟩
    exact (dist_triangle_right _ _ g).trans_lt
      ((add_lt_add (a' _ (by omega)) (a' _ le_rfl)).trans_eq (add_halves _))
  obtain ⟨a,ha,g,t⟩ := precompact pc
  refine ⟨a,ha,g,?_⟩
  simpa only [dist_self,zero_pow (by norm_num : 2 ≠ 0),Function.comp_def,F,
    sq φ c.continuous] using (t.dist (tendsto_const_nhds (x := g))).pow 2

variable {v : Space → E} {ρ : ℝ → ℝ} {χ : E → ℂ} {B : ℝ}

/-- Interior compactness including all momenta near the origin, even with a
singular scattering frequency that is continuous only away from zero. -/
theorem full_compact {m : ℝ} (hm : 0 < m)
    (ct : ContinuousOn ρ (Ioi 0)) (pr : ∀ r > 0, 0 ≤ ρ r)
    (cf : ContDiff ℝ ∞ φ)
    {τ : E → ℝ} {k : E → Space} (sym : ∀ p x, ⟪v p,x⟫ = symbol m (τ x) (k x) p)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    (cv : Continuous v) (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {U : Set E} (sub : tsupport χ ⊆ U)
    {u : ℕ → E × Space → ℂ} {a : ℕ → Channel → E × Space → ℂ} {h : ℕ → ℝ}
    (ph : ∀ n, 0 < h n) (pB : 0 ≤ B)
    (bf : ∀ n, BoundedBox χ P B (u n)) (ab : ∀ n j, BoundedBox χ P B (a n j))
    (law : ∀ n, InteriorLaw U P φ v (u n) (a n) ρ (h n)) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Lp ℂ 2 (volume : Measure E),
      Tendsto (fun n => ∫ x, ‖χ x * observe P φ (u (z n)) x - g x‖^2) atTop (𝓝 0) := by
  obtain ⟨M,bd⟩ := cutoff_bound cv c kc P B pB
  have bu := fun n => (bd (bf n) (ab n)).1
  have iu := fun n => (bu n).global kc (fun w hw => by
    simp [localize,image_eq_zero_of_notMem_tsupport hw])
  have eq : ∀ ψ n x, observe P ψ (localize χ (u n)) x = χ x * observe P ψ (u n) x := by
    intro ψ n x
    simp only [observe,mode,localize,Complex.real_smul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_left_comm _ _ _)
  simp_rw [← eq φ]
  refine restore (u := fun n => localize χ (u n)) cf (fun n => (bu n).1) (fun n => (iu n).1)
    (fun n => (iu n).2.1) (fun n => (iu n).2.2.2) ?_
  intro ψ d sp r pa away z
  simp_rw [eq ψ]
  exact interior_compact (u := u ∘ z) (a := a ∘ z) (h := h ∘ z) (P := P) (φ := ψ) hm ct pr pa away d sym freq cv c kc sub
    (fun n => ph (z n)) pB (fun n => bf (z n)) (fun n => ab (z n))
    (fun n b cb kb sub' ψ' c' sp' => law (z n) b cb kb sub' ψ' c' (sp'.trans sp))
