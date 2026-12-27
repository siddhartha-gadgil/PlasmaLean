/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportShift

/-! # The Lorentz term in the stopped weak kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample
open Pulse.Transport

variable {S C L : ℝ} {τ : ℕ → ℝ} {a : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ M N Q R δ : ℕ → ℝ} {G : ℕ → ℝ → Cell → Cell}
    {src : ∀ n, Source q (τ n) (ρ n) (M n) (N n) (Q n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)}
    {A : ℝ} {b : Space} {r : ℝ} {H : Space → Space} {V : MaxwellGroup.State}

def streamLimit (m q : Fin 6 → ℝ) (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (φ : Weight) (b : Space) (r : ℝ) (V : MaxwellGroup.State)
    (J : ℝ → MaxwellGroup.State) (H : Space → Space) :=
  ∫ t in (0:ℝ)..A,
    Transport.tested b r L g (streaming m q φ) (forced V (fun s => -J s)) H t

/-- All compact kinetic tests inside the observation ball use the same
Maxwell solution, driven by the six limit populations. -/
theorem weak_stream (w : Sample τ f S L C a s P F z g)
    (run : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n) (x n) (Y n) (u n) (f n))
    (pa : A ∈ Ico 0 S) (inc : Background (D ∘ z) (a ∘ z) b r A H)
    (response : Response p k u a z b r A V (sourceMoment m q L g)) :
    ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 A) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
        (ball b (r+1+A+1)).indicator (sourceMoment m q L g t)) ∧
      ∀ φ : Weight, (∀ i, ContDiff ℝ 1 (φ i)) → Test φ → Windowed φ b r →
        Tendsto (fun n => ∫ t in (0:ℝ)..A,
          moment (stream m q (E (k (z n)) (p (z n)) (u (z n)))
            (B (k (z n)) (p (z n)) (D (z n)) (u (z n))) (offsetTest (a (z n)) φ)) t
            (f (z n) t)) atTop (𝓝 (streamLimit m q A L g φ b r V J H)) := by
  obtain ⟨J,j,eq,W,e,d⟩ := response
  refine ⟨J,j,eq,?_⟩
  intro φ h v l
  obtain ⟨M,y⟩ := streaming_growth pm q h v.supp
  refine test_limit w pa inc d (fun _ t => Transport.response_bound V j t) y ?_ ?_
  · intro n
    exact (stream_test m q _ _ (offset_smooth (a (z n)) h)
      (offset_test (a (z n)) v).supp pm).continuous_moment (run (z n)).evolution.equation.cont
  intro n t
  exact Transport.pairing pm q h v.supp l t (f (z n) t) (e n t) (D (z n))

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
