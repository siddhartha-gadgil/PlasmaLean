/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapSample

/-! # Weak-star compactness of bounded discrepancies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

namespace Discrepancy
open scoped BoundedContinuousFunction

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {σ : Measure X} {C : ℝ} {f : ℕ → X → ℝ} {g : X → ℝ}

def Weak (σ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ w : X → ℝ, Integrable w σ →
    Tendsto (fun n => ∫ x, w x * f n x ∂σ) atTop (𝓝 (∫ x, w x * g x ∂σ))

theorem upgrade [σ.WeaklyRegular] (p : 0 < C)
    (m : ∀ n, Measurable (f n)) (b : ∀ n, ∀ᵐ x ∂σ, ‖f n x‖ ≤ C)
    (a : Measurable g) (d : ∀ᵐ x ∂σ, ‖g x‖ ≤ C)
    (h : ∀ w : X →ᵇ ℝ, Integrable (⇑w) σ →
      Tendsto (fun n => ∫ x, w x * f n x ∂σ) atTop (𝓝 (∫ x, w x * g x ∂σ))) :
    Weak σ f g := by
  intro w iw
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨v,i,j⟩ := iw.exists_boundedContinuous_integral_sub_le (show 0 < ε/4/C by positivity)
  have est (l : X → ℝ) (ml : Measurable l) (bl : ∀ᵐ x ∂σ, ‖l x‖ ≤ C) :
      dist (∫ x, w x*l x ∂σ) (∫ x, v x*l x ∂σ) ≤ ε/4 := by
    rw [dist_eq_norm_sub,← integral_sub (iw.mul_bdd ml.aestronglyMeasurable bl)
      (j.mul_bdd ml.aestronglyMeasurable bl)]
    refine le_trans ?_ ((le_div_iff₀ p).mp i)
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((iw.sub j).norm.mul_const C)
    filter_upwards [bl] with x r
    simp only [Pi.sub_apply,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left r (norm_nonneg _)
  filter_upwards [Metric.tendsto_nhds.mp (h v j) (ε/2) (by positivity)] with n hn
  exact (dist_triangle4 _ _ _ _).trans_lt
    (by have t := est _ (m n) (b n); have u := est _ a d; rw [dist_comm] at u; linarith)


theorem extract [SigmaFinite σ] [SecondCountableTopology X]
    (p : 0 ≤ C) (m : ∀ n, Measurable (f n)) (b : ∀ n, ∀ᵐ x ∂σ, f n x ∈ Icc 0 C) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc 0 C) ∧
      Weak σ (f ∘ z) g := by
  obtain ⟨τ,_,l,r⟩ := exists_isFiniteMeasure_absolutelyContinuous σ
  obtain ⟨z,hz,v,mv,bv,t⟩ := weak_density (σ:=τ) f m (fun n => r.ae_le (b n))
  let G := fun x => max 0 (min C (v x))
  have a : Measurable G := measurable_const.max (measurable_const.min mv)
  have c (x) : G x ∈ Icc 0 C := ⟨le_max_left _ _,max_le p (min_le_left _ _)⟩
  have e : G =ᵐ[τ] v := by
    filter_upwards [bv] with x hx
    simp [G,min_eq_right hx.2,max_eq_right hx.1]
  have u : Weak τ (f ∘ z) G := by
    refine upgrade (show 0 < C+1 by positivity) (fun n => m (z n)) ?_ a ?_ ?_
    · intro n
      filter_upwards [r.ae_le (b (z n))] with x hx
      rw [Function.comp_apply,Real.norm_of_nonneg hx.1]
      exact hx.2.trans (le_add_of_nonneg_right zero_le_one)
    · filter_upwards with x
      rw [Real.norm_of_nonneg (c x).1]
      exact (c x).2.trans (le_add_of_nonneg_right zero_le_one)
    intro w _
    rw [integral_congr_ae (show (fun x => w x*G x) =ᵐ[τ] (fun x => w x*v x) from
      e.mono fun _ h => congrArg (_ * ·) h)]
    exact t w (MemLp.of_bound w.continuous.aestronglyMeasurable ‖w‖
      (ae_of_all _ w.norm_coe_le_norm))
  refine ⟨z,hz,G,a,c,fun w iw => ?_⟩
  have h := u _ ((integrable_toReal_rnDeriv_mul_iff l).mpr iw)
  simp_rw [mul_assoc,integral_toReal_rnDeriv_mul l] at h
  exact h

omit [MetricSpace X] [BorelSpace X] in
theorem Weak.restrict_test {s : Set X} (h : Weak σ f g) (ms : MeasurableSet s)
    (hs : σ s < ⊤) : Tendsto (fun n => ∫ x in s, f n x ∂σ) atTop
      (𝓝 (∫ x in s, g x ∂σ)) := by
  have t := h _ ((integrableOn_const (C:=(1:ℝ)) hs.ne).integrable_indicator ms)
  have eq (u : X → ℝ) (x : X) : s.indicator (fun _ => (1:ℝ)) x * u x = s.indicator u x := by by_cases h : x ∈ s <;> simp [h]
  simpa only [eq,integral_indicator ms] using t

omit [MetricSpace X] [BorelSpace X] in
theorem dominance [SigmaFinite σ] {A D : X → ℝ} (w : Weak σ f g)
    (t : Weak σ (fun n x => |f n x-A x|) D)
    (m : ∀ n, Measurable (f n)) (b : ∀ n, ∀ᵐ x ∂σ, ‖f n x‖ ≤ C)
    (ma : Measurable A) (ba : ∀ᵐ x ∂σ, ‖A x‖ ≤ C)
    (mg : Measurable g) (bg : ∀ᵐ x ∂σ, ‖g x‖ ≤ C)
    (md : Measurable D) (bd : ∀ᵐ x ∂σ, ‖D x‖ ≤ C) :
    ∀ᵐ x ∂σ, |g x-A x| ≤ D x := by
  have I {s : Set X} (hs : σ s < ⊤) {u : X → ℝ} (a : Measurable u)
      (e : ∀ᵐ x ∂σ, ‖u x‖ ≤ C) : IntegrableOn u s σ := by
    let : IsFiniteMeasure (σ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact Integrable.of_bound a.aestronglyMeasurable C (ae_restrict_of_ae e)
  have l (s : Set X) (ms : MeasurableSet s) (hs : σ s < ⊤) :
      |∫ x in s, g x-A x ∂σ| ≤ ∫ x in s, D x ∂σ := by
    rw [integral_sub (I hs mg bg) (I hs ma ba)]
    refine le_of_tendsto_of_tendsto' (((w.restrict_test ms hs).sub_const _).abs)
      (t.restrict_test ms hs) ?_
    intro n
    rw [← integral_sub (I hs (m n) (b n)) (I hs ma ba)]
    exact abs_integral_le_integral_abs
  have h₁ : 0 ≤ᵐ[σ] fun x => D x-(g x-A x) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hs => (I hs md bd).sub ((I hs mg bg).sub (I hs ma ba))) ?_
    intro s ms hs
    erw [integral_sub (I hs md bd) ((I hs mg bg).sub (I hs ma ba))]
    exact sub_nonneg.mpr (abs_le.mp (l s ms hs)).2
  have h₂ : 0 ≤ᵐ[σ] fun x => D x+(g x-A x) := by
    refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
      (fun s _ hs => (I hs md bd).add ((I hs mg bg).sub (I hs ma ba))) ?_
    intro s ms hs
    erw [integral_add (I hs md bd) ((I hs mg bg).sub (I hs ma ba))]
    simp only [Pi.sub_apply]
    linarith [(abs_le.mp (l s ms hs)).1]
  filter_upwards [h₁,h₂] with x i j
  simp only [Pi.zero_apply] at i j
  rw [abs_le]
  constructor <;> linarith

theorem six [SigmaFinite σ] [SecondCountableTopology X] {U : Fin 6 → ℕ → X → ℝ}
    (p : 0 ≤ C) (m : ∀ i n, Measurable (U i n))
    (b : ∀ i n, ∀ᵐ x ∂σ, U i n x ∈ Icc 0 C) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Fin 6 → X → ℝ, ∀ i,
      Measurable (g i) ∧ (∀ x, g i x ∈ Icc 0 C) ∧ Weak σ (U i ∘ z) (g i) := by
  have e (S : Finset (Fin 6)) : ∃ z : ℕ → ℕ, StrictMono z ∧ ∀ i ∈ S, ∃ f,
      Measurable f ∧ (∀ x, f x ∈ Icc 0 C) ∧ Weak σ (U i ∘ z) f := by
    induction S using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,w⟩ := ih
      obtain ⟨a,ha,g,mg,t,l⟩ := extract (f:=U i ∘ z) p (fun n => m i (z n))
        (fun n => b i (z n))
      refine ⟨z ∘ a,hz.comp ha,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|u
      · exact ⟨g,mg,t,l⟩
      obtain ⟨f,m,k,r⟩ := w j u
      exact ⟨f,m,k,fun φ c => (r φ c).comp ha.tendsto_atTop⟩
  obtain ⟨z,hz,w⟩ := e Finset.univ
  choose g mg using fun i => w i (Finset.mem_univ _)
  exact ⟨z,hz,g,mg⟩

end Discrepancy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
