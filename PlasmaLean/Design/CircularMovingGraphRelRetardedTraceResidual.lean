/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceBounds

/-! # Local source bounds for the spatial cone law -/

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

open Average (Spacetime)

theorem gain_minus_loss (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, |(a.spatial t (f t) - ρ • f t) z| ≤ ρ * (M + T*N) + N := by
  have s := RelFiber.lift_safe ENNReal.one_ne_top a.joint a.lip a.zero a.safe
  have b := r.evolution.box t ht
  filter_upwards [b,s.gain t ht _ b,Lp.coeFn_sub (a.spatial t (f t)) (ρ • f t),
    Lp.coeFn_smul ρ (f t)] with z hz hh hs hm
  change _ ≤ a.spatial t (f t) z ∧ a.spatial t (f t) z ≤ _ at hh
  rw [hs,Pi.sub_apply,hm,Pi.smul_apply,smul_eq_mul]
  have u := mul_le_mul_of_nonneg_left (show M+t*N ≤ M+T*N from
    add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 s.growth)) s.loss
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hz.2 s.loss,s.growth,hh.1],
    by linarith [mul_nonneg s.loss hz.1,hh.2]⟩

theorem uniform_residual (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A T ρ M N : ℝ)
    (c : ∀ i, ContDiff ℝ 2 (χ i)) (s : ∀ i, HasCompactSupport (χ i))
    {K : Set Spacetime} (cp : IsCompact K)
    {L ε : ℝ} (pe : 0 < ε) (b : Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ P R : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
      {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
      {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total},
      Pulse a h m pm k p D δ R x₀ u₀ u f → 0 < δ →
      let d := Test.density (φ:=χ) ⟨fun i => (c i).continuous,s⟩
      let l := (stream_test m q (E k p u) (B k p D u) (fun i => (c i).of_le
        (by norm_num : (1:ℕ∞ω) ≤ 2)) s pm).density
      ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν,
        WithLp.toLp 2 (t,z.1) ∈ K → ‖(E k p u).val t z.1‖ ≤ A →
        ‖(B k p D u).val t z.1‖ ≤ A → ε ≤ ‖z.2.2‖ → ‖z.2.2‖ ≤ L →
        |residual a h δ f d l t z| ≤ C := by
  have j : Test χ := ⟨fun i => (c i).continuous,s⟩
  have g i := (c i).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  obtain ⟨C,pc,dc⟩ := j.generator_bound (h:=h) c cp pe b
  obtain ⟨V,pv,dv⟩ := uniform_stream pm q A g s
  refine ⟨|ρ*(M+T*N)+N|+C+V,by positivity,?_⟩
  intro δ P R G a k p D x₀ u₀ u f r pd d l t ht
  let y := a.spatial t (f t) - ρ • f t
  let v := (multi h δ).generator 1 δ (d t)
  filter_upwards [r.gain_minus_loss ht,dc _ pd t,
    (stream_test m q (E k p u) (B k p D u) g s pm).density_ae t,
    Lp.coeFn_add y v,Lp.coeFn_sub (y+v) (l t)] with z h1 h2 h3 h4 h5
  intro kz ez bz lo hi
  change |(y + v - l t) z| ≤ _
  change l t z = _ at h3
  rw [h5,Pi.sub_apply,h4,Pi.add_apply,h3]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h1.trans (le_abs_self _)) (h2 kz lo hi))) (dv _ _ _ _ ez bz _))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
