/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapLocal
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothCurrentLimit

/-! # Strong convergence of sampled fields on stopped kinetic trajectories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff


variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {τ ρ M N P R δ : ℕ → ℝ} {G : ℕ → ℝ → Cell → Cell}
    {src : ∀ n, Source q (τ n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total}
    {T L C : ℝ} {c : ℕ → Space} {h : ℕ → ℝ} {V : MaxwellGroup.State}
    {a : Space} {r : ℝ} {j : ℝ → Space → Fiber}

/-- Uniformly in time on every closed subinterval below the limiting stop,
the translated Maxwell observation converges in local field energy. -/
theorem sampled_fields
    (b : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n) (x n) (Y n) (u n) (f n))
    (pt : 0 ≤ T) (reach : ∀ᶠ n in atTop, T ≤ τ n)
    (unit : ∀ n, (k n).UnitAt (h n)) (d : Tendsto h atTop (𝓝 0))
    (cf : ∀ n, M n + τ n*N n ≤ C)
    (off : ∀ n t, t ∈ Icc 0 (τ n) → ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f n t z = 0)
    (i : Tendsto (fun n => localization a (r+1+T) (MaxwellGroup.Kernel.moved (-c n) (Y n)))
      atTop (𝓝 (localization a (r+1+T) V)))
    (v : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y,
      Tendsto (fun n => current m q pm (f n t) (c n+y)) atTop (𝓝 (j t y))) :
    ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume] (ball a (r+1+T+1)).indicator (j t)) ∧
    ∃ W : ℕ → ℝ → MaxwellGroup.State,
      (∀ n t, ∀ᵐ y, W n t y = (k n).observe (extend (p n) (u n) t) (c n+y)) ∧
      TendstoUniformlyOn (fun n t => localization a r (W n t))
        (fun t => localization a r (forced V (fun s => -J s) t)) atTop (Icc 0 T) := by

  refine MaxwellGroup.Kernel.sampled_of_ae (C := CapLocal.ceiling q C L)
    (fun n => (b n).evolution.field) pt reach unit d i ?_ ?_
  · intro n
    filter_upwards with t
    let s := projIcc 0 (τ n) (p n) t
    have l := (add_le_add_right (mul_le_mul_of_nonneg_right s.property.2
      (src n).safe.growth) (M n)).trans (cf n)
    have g := CapLocal.bounded_moments m q pm
      (((b n).evolution.box s.val s.property).mono l) (off n s.val s.property)
    filter_upwards [(measurePreserving_add_left volume (c n)).quasiMeasurePreserving.ae g]
      with y w _
    exact w.2
  · filter_upwards [v,ae_restrict_mem measurableSet_Ioc] with t w l
    filter_upwards [w] with y g _
    refine g.congr' ?_
    filter_upwards [reach] with n e
    change _ = current m q pm (f n (projIcc 0 (τ n) (p n) t).val) (c n + y)
    rw [projIcc_of_mem _ (show t ∈ Icc 0 (τ n) from ⟨l.1.le,l.2.trans e⟩)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
