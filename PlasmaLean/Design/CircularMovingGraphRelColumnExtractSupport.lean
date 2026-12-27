/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnExtractEnvelope

/-! # Uniform electric, magnetic and momentum bounds on late column runs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P R W D L K : ℝ}
    {h δ S : ℕ → ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {angle : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (angle i)}
    {p : 0 ≤ T} {k : ℕ → MaxwellGroup.Kernel} {x₀ : Total}
    {u : ℕ → History T} {f : ℕ → ℝ → Total} {H : ℝ → Space}
    {v : MemLp (traceField axis W H) 2 volume}
    {Y : Screen}

/-- On the occupied spatial ball the approximating fields are bounded by
the sum of the incident wave, the limiting field estimate, and one.
Consequently the momenta stay inside a fixed and strictly smaller ball
when the common upper threshold is used. -/
theorem late_support
    (r : ∀ n, Model m q pm (k n) p noField axis W (ρ+(δ n)⁻¹) M N P R (a.gain hr (δ n))
      x₀ (RelBackground.coilState v) (u n) (f n))
    (start : Start q M P R x₀) (pr : 0 ≤ R) (pd : ∀ n, 0 < δ n)
    (unit : ∀ n, (k n).UnitAt (h n)) (small : ∀ n, h n ≤ 1)
    (tangent : ∀ z, H z 2 = 0) (bd : ∀ y, ‖H y‖ ≤ D)
    (wide : (R+T+T+1)+T+2+2*(R+T+T+1) ≤ W)
    (w : ∀ n, Stop q (E (k n) p (u n)) (R+T) P T L (S n))
    (done : ∀ᶠ n in atTop, S n = T)
    (conv : TendstoLocallyUniformly (fun n => stopField (r n).signal (S n)) Y atTop)
    (bound : ∀ t ∈ Icc 0 T, ∀ x, ‖Y (t,x)‖ ≤ K) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T,
      (∀ x ∈ closedBall (0:Space) (R+T), ‖(E (k n) p (u n)).val t x‖ ≤ D+K+1 ∧
        ‖(B (k n) p noField (u n)).val t x‖ ≤ D+K+1) ∧
      (∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 (P+‖q‖*(D+K+1)*t) → f n t y = 0) := by
  have lim : Tendsto S atTop (𝓝 T) := tendsto_const_nhds.congr' (done.mono fun _ e => e.symm)
  filter_upwards [done,stopped_bound (fun n => (w n).pos.le)
    (fun n => (w n).le) lim conv bound (R+T)] with n eq j
  have i : Line.Incident (profile (k n) (RelBackground.coilState v)) D :=
    ⟨(profile_cont _ _).measurable,profile_bound v (unit n) bd⟩
  have both (t) (ht : t ∈ Icc 0 T) (x) (hx : x ∈ closedBall (0:Space) (R+T)) :
      ‖(E (k n) p (u n)).val t x‖ ≤ D+K+1 ∧
      ‖(B (k n) p noField (u n)).val t x‖ ≤ D+K+1 := by
    have l : |⟪x,axis⟫| ≤ R+T := by
      have h := abs_real_inner_le_norm x axis
      rw [axis_norm,mul_one] at h
      exact h.trans (mem_closedBall_zero_iff.mp hx)
    obtain ⟨e,b⟩ := (r n).planar (unit n) (small n) tangent wide ht hx
    have a := j t (by rwa [eq]) _ l
    rw [e,b,(Line.split _ _ _).1,(Line.split _ _ _).2,add_assoc D]
    exact ⟨(norm_add_le _ _).trans (add_le_add (Kinetic.incident_bound i _).1 a.1),
      (norm_add_le _ _).trans (add_le_add (Kinetic.incident_bound i _).2 a.2)⟩
  intro t ht
  refine ⟨both t ht,?_⟩
  have m := momentum pm (E (k n) p (u n)) (B (k n) p noField (u n))
    (g:=fun _ => ‖q‖*(D+K+1)) a hr (pd n) pr continuous_const
    (fun s hs x hx => mul_le_mul_of_nonneg_left (both s hs x hx).1 (norm_nonneg _))
    start.spatial start.momentum (r n).equation ht
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t] at m
  exact m

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
