/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCostSource

/-! # A uniform normal derivative bound for translated current averages -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal

namespace Column

variable {m : Fin 6 → ℝ} {σ L : ℝ} {j : Fin 3}
    {r : Fin 6 → ℝ → ℝ}

private theorem time_cost {t S B R : ℝ} {g : ℝ → ℝ}
    (p : 0 ≤ t) (d : t ≤ S) (u : 0 ≤ B) (v : 0 ≤ R)
    (l : ∀ s ∈ Icc 0 t, |g s| ≤ B*R) :
    |∫ s in (0:ℝ)..t, g s| ≤ |S| * B * R := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B*R) ?_).trans ?_
  · intro s h
    rw [uIoc_of_le p] at h
    exact (Real.norm_eq_abs _).trans_le (l _ (Ioc_subset_Icc_self h))
  rw [sub_zero,abs_of_nonneg p]
  exact (mul_le_mul_of_nonneg_left (d.trans (le_abs_self _)) (mul_nonneg u v)).trans_eq (by ring)

/-- A bound uniform over the smoothing kernel and jump time step, at
a fixed momentum stop. Fields need only be bounded on the moving test.
The side moment vanishes for tangentially translation-invariant data. -/
theorem current_cost (pm : ∀ i, 0 < m i) (mode : Mode σ j) (q : Fin 6 → ℝ)
    (sg : Pulse.Sample.Singular L r) (S ρ M N F : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T P δ t : ℝ} {G : ℝ → Cell → Cell}
      {a : Source q T ρ M N P G} {h : ∀ i, Measurable (r i)}
      {D H : Flight.Field} {x₀ : Total} {f : ℝ → Total} {χ : Space → ℝ},
      Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f →
      Supported T f → Supported T (fun v => a.net h δ v (f v)) →
      T ≤ S → P ≤ L → 0 < δ →
      (∀ s ∈ Icc 0 T, Box (M+s*N) (f s)) →
      (∀ s ∈ Icc 0 T, ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 L → f s z = 0) →
      ContDiff ℝ 1 χ → HasCompactSupport χ → t ∈ Icc 0 T →
      (∀ s ∈ Icc 0 t, ∀ x, χ (x - (σ*(s-t)) • axis) ≠ 0 →
        ‖D.val s x‖ + ‖H.val s x‖ ≤ F) →
      (∀ s ∈ Icc 0 t, Pulse.moment (sideW m q σ j t χ) s (f s) = 0) →
      |∫ s in (0:ℝ)..t, Pulse.moment (gradientW m q σ j t χ) s (f s)| ≤ K * ∫ x, |χ x| := by
  obtain ⟨A,k⟩ := moment_bound pm mode q sg
  let C := M+S*N
  let X := |C| * A * capacity L
  let Y := |(ρ*C+N)+ρ*C| * A * capacity L + X
  let Z := |C| * (A * (‖q‖ * |F|)) * capacity L
  have pa := k.nonneg
  have pl := capacity_nonneg L
  have px : 0 ≤ X := by unfold X; positivity
  have py : 0 ≤ Y := by unfold Y; positivity
  have pz : 0 ≤ Z := by unfold Z; positivity
  refine ⟨X+X+|S| * Y+|S| * Z,by positivity,?_⟩
  intro T P δ t G a h D H x₀ f χ sol sf sn ts l pd b cap c u ht fields side
  have d (s : ℝ) (hs : s ∈ Icc 0 T) : M+s*N ≤ C :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs.2.trans ts) a.safe.growth)
  have init : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have z : (∫ s in (0:ℝ)..t, Pulse.moment (sideW m q σ j t χ) s (f s)) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => 0) ?_) intervalIntegral.integral_zero
    rw [uIcc_of_le ht.1]
    exact fun s hs => side s hs
  have i : Integrable χ := c.continuous.integrable_of_hasCompactSupport u
  have e (s : ℝ) (hs : s ∈ Icc 0 T) :
      |Pulse.moment (probeW m q σ j t χ) s (f s)| ≤ X * ∫ x, |χ x| :=
    k.probe i (test_box ((b s hs).mono (d s hs))) (cap s hs) t s
  have y : 0 ≤ ∫ x, |χ x| := integral_nonneg (fun _ => abs_nonneg _)
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have ne : |∫ s in (0:ℝ)..t, Pulse.moment (probeW m q σ j t χ) s (a.net h δ s (f s))| ≤
      |S| * Y * ∫ x, |χ x| :=
    time_cost ht.1 (ht.2.trans ts) py y fun s hs =>
      k.net a h pd c.continuous u (sub hs) l (d s (sub hs)) (b s (sub hs)) (cap s (sub hs)) t
  have fo : |∫ s in (0:ℝ)..t, Pulse.moment (forceW m q D H σ j t χ) s (f s)| ≤
      |S| * Z * ∫ x, |χ x| :=
    time_cost ht.1 (ht.2.trans ts) pz y fun s hs =>
      k.force i ((b s (sub hs)).mono (d s (sub hs))) (cap s (sub hs)) (fields s hs)
  rw [current_identity sol sf sn mode c ht,z,add_zero,
    ← sol.initial (streaming m q pm D H) init.2,add_mul,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (e 0 init) (e t ht))) ne)) fo)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
