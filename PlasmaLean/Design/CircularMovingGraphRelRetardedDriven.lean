/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedRaw
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar

/-! # Transferring the regularizer to the final test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields Set MeasureTheory Filter Topology MaxwellGroup Flight Flight.Species RelJump
open MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (v : Pulse a h m pm k p D δ R x₀ u₀ u f)

open Pulse.Retarded

theorem Pulse.Retarded.probe_read (k : MaxwellGroup.Kernel) (U : MaxwellGroup.State) (y e : Space)
    (L : Fiber →L[ℝ] Space) :
    ⟪L (k.observe U y),e⟫ = ∫ x, k.f (x-y) * ⟪L (U x),e⟫ := by
  rw [MaxwellGroup.Kernel.observe,← L.integral_comp_comm (k.observe_int U y),
    real_inner_comm,← integral_inner (L.integrable_comp (k.observe_int U y))]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm,map_smul,real_inner_smul_left,← k.even (x-y),neg_sub]

/- Both observed driven fields as raw kinetic moments with a common doubled regularizer. -/
include v in
theorem Pulse.driven_moments
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0)
    (t : Window T) (x e : Space) :
    let Y := u t - MaxwellGroup.free t.val u₀
    let K := doubled k x
    ⟪readE (k.observe Y x),e⟫ =
      1/(4*Real.pi) * (∫ s in (0:ℝ)..t.val, ∫ θ : Ray,
        moment (light K t.val θ (charge m q e) (Retarded.electric m q e)) s (f s) ∂sphereLaw) ∧
    ⟪readB (k.observe Y x),e⟫ =
      1/(4*Real.pi) * (∫ s in (0:ℝ)..t.val, ∫ θ : Ray,
        moment (light K t.val θ 0 (Retarded.magnetic m q e)) s (f s) ∂sphereLaw) := by
  have c : ContDiff ℝ ∞ (fun y => k.f (y-x)) := k.smooth.comp (contDiff_id.sub contDiff_const)
  have w : HasCompactSupport (fun y => k.f (y-x)) :=
    k.compact.comp_homeomorph (Homeomorph.subRight x)
  have d : ContDiff ℝ 1 (fun y => k.f (y-x)) := c.of_le (by simp)
  have g := v.scalar_retarded z t c w e
  dsimp only at g ⊢
  simp_rw [raw_e m q pm k d w,raw_b m q pm k d w,intervalIntegral.integral_const_mul] at g
  rw [probe_read,probe_read]
  exact g

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
