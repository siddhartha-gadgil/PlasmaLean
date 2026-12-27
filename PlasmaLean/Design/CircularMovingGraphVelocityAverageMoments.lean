/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphVelocityAverageDense
public import PlasmaLean.Design.CircularMovingGraphAngularStep

/-! # Strong local moments for nonlinear collision kernels -/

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




open Kernel.Local
variable {P M : ℝ} {χ : E → ℂ} {K : Set E}
  {u : ℕ → E → Space → ℝ} {f : E → Space → ℝ}

def complexify (f : E → Space → ℝ) (w : E × Space) : ℂ := f w.1 w.2

def WeakMoments (μ : Measure E) (P : ℝ) (u : ℕ → E → Space → ℝ)
    (f : E → Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → ∀ S : Set E, MeasurableSet S → Tendsto
    (fun n => ∫ x in S, Kernel.Local.average (ν P) φ (u n) x ∂μ) atTop
      (𝓝 (∫ x in S, Kernel.Local.average (ν P) φ f x ∂μ))

theorem all_moments (mk : MeasurableSet K) (fk : volume K < ⊤) (one : ∀ x ∈ K, χ x = 1)
    (a : ∀ n, Phase (volume.restrict K) (ν P) M (u n))
    (b : Phase (volume.restrict K) (ν P) M f)
    (weak : WeakMoments (volume.restrict K) P u f)
    (sub : ∀ φ : ℕ → Space → ℝ, (∀ j, ContDiff ℝ ∞ (φ j)) →
      ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : ℕ → Lp ℂ 2 (volume : Measure E),
      ∀ᵐ x ∂volume, ∀ j, Tendsto
        (fun n => χ x * observe P (φ j) (complexify (u (z n))) x) atTop (𝓝 (g j x))) :
    ∃ z : ℕ → ℕ, StrictMono z ∧
      (∀ᵐ x ∂volume.restrict K, ∀ φ : Space → ℝ, Continuous φ →
        Tendsto (fun n => Kernel.Local.average (ν P) φ (u (z n)) x) atTop
          (𝓝 (Kernel.Local.average (ν P) φ f x))) ∧
      StrongMoments (volume.restrict K) (ν P) (u ∘ z) f ∧
      ∀ φ : Space → ℝ, Continuous φ →
        Tendsto (fun n => ∫ x in K, ‖Kernel.Local.average (ν P) φ (u (z n)) x -
          Kernel.Local.average (ν P) φ f x‖^2) atTop (𝓝 0) := by
  have fin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using fk⟩
  obtain ⟨d,c,h⟩ := determining P
  obtain ⟨z,hz,g,t⟩ := sub d c
  have e : ∀ n x j, observe P (d j) (complexify (u (z n))) x =
      (Kernel.Local.average (ν P) (d j) (u (z n)) x : ℂ) := by
    intro n x j
    simp [observe,mode,complexify,Kernel.Local.average,ν,Complex.real_smul,← integral_complex_ofReal]
  have r : ∀ᵐ x ∂volume.restrict K, ∀ j, Tendsto
      (fun n => Kernel.Local.average (ν P) (d j) (u (z n)) x) atTop (𝓝 (g j x).re) := by
    filter_upwards [ae_restrict_of_ae t,ae_restrict_mem (s := K) (by assumption)] with x hx hy
    intro j
    simpa [e,one x hy,Function.comp_def] using (Complex.continuous_re.tendsto _).comp (hx j)
  have eq : ∀ᵐ x ∂volume.restrict K, ∀ j, (g j x).re = Kernel.Local.average (ν P) (d j) f x := by
    refine ae_all_iff.mpr fun j => identify (g := fun x => (g j x).re)
      ((((Lp.memLp (g j)).restrict K).integrable (by norm_num)).re) (c j).continuous (fun n => a (z n)) b
      (r.mono fun x hx => hx j) (fun S m => (weak _ (c j) S m).comp hz.tendsto_atTop)
  have lim := extend_family c h (fun n => a (z n)) b
    (r.and eq |>.mono fun x hx j => by rw [← hx.2 j]; exact hx.1 j)
  refine ⟨z,hz,lim,fun φ cf _ => ?_,fun φ cf => moments (fun n => a (z n)) b lim φ cf 2 (by norm_num)⟩
  simpa [normOne,Function.comp] using moments (fun n => a (z n)) b lim φ cf 1 (by norm_num)

theorem phase_box {B : ℝ} (mk : MeasurableSet K) (one : ∀ x ∈ K, χ x = 1)
    (bf : BoundedBox χ P B (complexify f)) :
    Phase (volume.restrict K) (ν P) (volume.real (closedBall (0 : Space) P)*B) f := by
  have me : Measurable (Function.uncurry f) := by
    exact Complex.continuous_re.measurable.comp bf.1
  refine ⟨me,?_⟩
  filter_upwards [ae_restrict_mem mk,ae_restrict_of_ae (Measure.ae_ae_of_ae_prod bf.2)]
    with x hx h
  have z : x ∈ tsupport χ := subset_tsupport χ (by simp [one x hx])
  have y : ∀ᵐ p ∂ν P, ‖f x p‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall,h] with p hp hw
    simpa [complexify] using hw ⟨z,hp⟩
  have fin : IsFiniteMeasure (ν P) := ⟨by simpa only [ν,Measure.restrict_apply_univ] using (measure_closedBall_lt_top (μ := volume) (x := (0 : Space)) (r := P))⟩
  have i := Integrable.of_bound (me.of_uncurry_left (x := x)).aestronglyMeasurable B y
  refine ⟨i,?_⟩
  rw [← smul_eq_mul,← setIntegral_const]
  exact integral_mono_ae i.norm (integrable_const _) y

variable {v : Space → E} {ρ : ℝ → ℝ} {B : ℝ}

/-- Strong local moments, simultaneously for every continuous test, along one
subsequence of localized kinetic approximations converging weakly to f. -/
theorem kinetic_moments {m : ℝ} (hm : 0 < m)
    (ct : ContinuousOn ρ (Ioi 0)) (pr : ∀ r > 0, 0 ≤ ρ r)
    {τ : E → ℝ} {k : E → Space} (sym : ∀ p x, ⟪v p,x⟫ = symbol m (τ x) (k x) p)
    (freq : ∀ x, ‖x‖ ≤ |τ x| + ‖k x‖)
    (cv : Continuous v) (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {U : Set E} (sub : tsupport χ ⊆ U)
    {a : ℕ → Channel → E × Space → ℂ} {h : ℕ → ℝ}
    (ph : ∀ n, 0 < h n) (pB : 0 ≤ B)
    (bf : ∀ n, BoundedBox χ P B (complexify (u n))) (ab : ∀ n j, BoundedBox χ P B (a n j))
    (law : ∀ n, InteriorLaw U P (fun _ => (1:ℝ)) v (complexify (u n)) (a n) ρ (h n))
    (mk : MeasurableSet K) (fk : volume K < ⊤) (one : ∀ x ∈ K, χ x = 1)
    (b : BoundedBox χ P B (complexify f))
    (weak : WeakMoments (volume.restrict K) P u f) :
    ∃ z : ℕ → ℕ, StrictMono z ∧
      (∀ᵐ x ∂volume.restrict K, ∀ φ : Space → ℝ, Continuous φ →
        Tendsto (fun n => Kernel.Local.average (ν P) φ (u (z n)) x) atTop
          (𝓝 (Kernel.Local.average (ν P) φ f x))) ∧
      StrongMoments (volume.restrict K) (ν P) (u ∘ z) f ∧
      ∀ φ : Space → ℝ, Continuous φ →
        Tendsto (fun n => ∫ x in K, ‖Kernel.Local.average (ν P) φ (u (z n)) x -
          Kernel.Local.average (ν P) φ f x‖^2) atTop (𝓝 0) := by
  refine all_moments mk fk one (fun n => phase_box mk one (bf n)) (phase_box mk one b)
    weak ?_
  intro ψ d
  have y : ∀ n j, InteriorLaw U P (ψ j) v (complexify (u n)) (a n) ρ (h n) := by
    intro n j β cb kb sb ζ cz _
    exact law n β cb kb sb ζ cz (fun x _ => subset_tsupport _ (by simp))
  obtain ⟨z,hz,g,_,t⟩ := family_ae (u := fun n => complexify (u n)) hm ct pr d sym freq
    cv c kc sub ph pB bf ab y
  exact ⟨z,hz,g,t⟩
