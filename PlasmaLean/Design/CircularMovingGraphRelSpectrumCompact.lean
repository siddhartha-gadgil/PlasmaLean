/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumForce

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime)

theorem compact_moment {q m : Fin 6 → ℝ} {T : ℝ} {ρ M N P R δ : ℕ → ℝ}
    {G : ℕ → ℝ → Cell → Cell}
    {a : ∀ n, Source q T (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : 0 ≤ T} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    (r : ∀ n, Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (i : Fin 6) (ct : ContinuousOn (rate i) (Ioi 0)) (pr : ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) {C : ℝ} (cf : ∀ n, M n+T*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T*N n)+N n ≤ C)
    {χ : Spacetime → ℂ} (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    (sub : tsupport χ ⊆ slab T)
    {J : ℝ} (bd : ∀ n, (∫ x in tsupport χ, (intensity (E (k n) p (u n))
      (B (k n) p (D n) (u n)) x)^2) ≤ J)
    {F : ℕ → XP → ℝ} (mf : ∀ n, Measurable (F n)) (fi : ∀ n, Integrable (F n) volume)
    (ri : ∀ n, Represents T i (f n) (F n))
    {L : ℝ} {φ : Space → ℝ} (d : ContDiff ℝ ∞ φ) (s : tsupport φ ⊆ closedBall 0 L) :
    ∃ z : ℕ → ℕ, StrictMono z ∧ ∃ g : Lp ℂ 2 (volume : Measure Spacetime),
      Tendsto (fun n => ∫ x, ‖χ x * Average.observe L φ (fun w => F (z n) w) x -
        g x‖^2) atTop (𝓝 0) := by
  choose A ma ai ra using fun n => path_representative (r n).spatial_cont T i
  let Y := fun n => phaseForce (m i) (q i) (E (k n) p (u n)) (B (k n) p (D n) (u n))
  have bounds := fun n => (r n).density_bounds i (ri n) (ra n) (mf n) (ma n)
    sub L (cf n) (ca n)
  obtain ⟨K,b⟩ := kc.exists_bound_of_continuous c.continuous
  have pc : 0 ≤ C := (add_nonneg (a 0).safe.start.le (mul_nonneg p (a 0).safe.growth)).trans (cf 0)
  exact compact_square (u:=fun n z => F n z)
    (a:=fun n j z => coefficient (F n) (A n) (Y n) j z)
    (pm i) ct pr d c kc sub pd pc (fun n => (bounds n).1)
    (fun n => (bounds n).2 (Y n))
    (fun n => force_square (A:=A n) (pm i) (q i) _ _ c.continuous kc b (bounds n).1 (bd n))
    (fun n => (r n).interior_law i (ri n) (ra n) (fi n) (ai n) s)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
