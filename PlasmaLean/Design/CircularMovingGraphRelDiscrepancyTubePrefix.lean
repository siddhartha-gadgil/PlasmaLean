/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyTubeInputs

/-! # Application of the measured pulse comparison on a planar box -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
open Average (Spacetime)

namespace Discrepancy

namespace Comparison

open Sample Transport

open Column Column.Sheet Column.Change Rel.Transfer Rel.Kernel Rel.Kernel.Local.Reaction Planar
open Column.Change.WeakSpin

variable {T e B P N Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (c : Coordinates) (r : Realization T e B P N Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}
    {S A C R ε K : ℝ} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total} {a : ℕ → Space}
    {s : Sensors} {g : Fin 6 → Spacetime → Space → ℝ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z ι : ℕ → ℕ}
    {M : Fin 6 → XP → ℝ} {δ : ℕ → ℝ}
    {D : Set Space} {φ χ : Weight} {ψ : Spacetime → ℝ} {W : Fin 6 → ℝ → ℝ}
    {U : Spacetime → Values} {V : ℕ → Spacetime → Values} {F₀ : ℕ → Profile}

variable {Y : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Wedge.Remove.Domain → ℝ} {f₁ : Cone.Box}

theorem Prefix.tube
    (p : Prefix c r S T C (2*R) (Rotate.physical c D) τ f a s F z ι g Q K δ V U F₀ M)
    (pos : ∀ i, 0 ≤ α i) (law : ∀ i s, 0 < s → angle i s = α i/s^3)
    (u : Measurable U) (bd : ∀ᵐ x ∂volume.restrict (sectionSet T (Rotate.physical c D)), ‖U x‖ ≤ Y)
    (init : Matched c r T (Rotate.physical c D) (2*R) F₀)
    (meas : ∀ i, Measurable (M i))
    (hm : ∀ i, ∀ᵐ y ∂zone T (Rotate.physical c D) (2*R), M i y = m i (Rotate.change c y))
    (hf : ∀ᵐ x ∂volume.restrict (sectionSet T (Rotate.physical c D)),
      fieldGap c r U x = Wedge.Packet.gap f₁ (Rotate.point c x)) :
    Rotate.Tube c r D R K U M m f₁ := by
  refine ⟨(Rotate.position c).isCompact_preimage.mp p.dynamics.compact,p.cap,meas,hm,hf,
    ?_,p.absolute c r pos law u bd init⟩
  intro φ t i
  exact (p.dynamics.operators (charges e) t.smooth t.compact i).2.target

theorem dynamics_of_window {x : Space} {ρ : ℝ}
    (c : IsCompact D) (j : D ⊆ ball x ρ)
    (l : Sample.Singular R angle) (m : ∀ i, Measurable (angle i))
    (pd : ∀ n, 0 < δ n) (t : Tendsto δ atTop (𝓝[>] 0))
    (v : ∀ n, IntegrableOn (V n) (window T x ρ)) (u : IntegrableOn U (window T x ρ))
    (z : Tendsto (fun n => ∫ y in window T x ρ, ‖V n y - U y‖) atTop (𝓝 0)) :
    Dynamics T D R masses angle δ V U := by
  have b : sectionSet T D ⊆ window T x ρ := fun y h => ⟨h.1,j h.2⟩
  refine ⟨c,masses_pos,l,m,pd,t,fun n => (v n).mono_set b,u.mono_set b,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ z
  exact fun n => setIntegral_mono_set ((v n).sub u).norm
    (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall b)

end Comparison

end Discrepancy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
