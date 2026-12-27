/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitTrace
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitWeak
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportWeak

/-! # The limiting six-species weak equation in a common observation ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Sample

variable {S C L : ℝ} {T : ℕ → ℝ} {c : ℕ → Space} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters} {K : Set Spacetime}
    {ψ : Spacetime → Species.Momentum → ℝ}
    {b : Calibrated} {q : Fin 6 → ℝ} {M N Q : ℕ → ℝ}
    {src : ∀ n, Source q (T n) (P.loss + Sensors.shift P) (M n) (N n) (Q n)
      (Mild.combined P (s.theta b) (s.gain b P))}
    {φ : Weight} {A : ℝ} {m : Fin 6 → ℝ} {R δ : ℕ → ℝ}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ∀ n, History (T n)}

variable (r : ∀ n, Mild.Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T n*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)


variable (w : Sample T f S L C c s P F z g)
    {G : Species.Phase → ℝ} {center : Space} {radius : ℝ}
    {V : MaxwellGroup.State} {H : Space → Space}
    (sing : Singular L rate) (pd : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (init : ∀ φ, Test φ → Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n)))
      atTop (𝓝 (initialMoment φ G)))
    (a : A ∈ Ioo 0 S)
    (inc : Transport.Background (D ∘ z) (c ∘ z) center radius A H)
    (response : Response p k u c z center radius A V (sourceMoment m q L g))

/-- Value of the terminal test moment predicted by the local weak equation.
The angular operator acts on tests, with the sign of the spherical Laplacian.
The Lorentz term includes the time derivative of the test. -/
def terminal (s : Sensors) (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ)
    (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ) (G : Species.Phase → ℝ)
    (center : Space) (radius : ℝ) (V : MaxwellGroup.State)
    (J : ℝ → MaxwellGroup.State) (H : Space → Space) (φ : Weight) :=
  initialMoment φ G +
    ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) + angularLimit A L g φ rate) +
    streamLimit m q A L g φ center radius V J H

include r box fuel w sing pd lim init a inc response

/-- The weak Vlasov, collision and angular balance on one observation ball.
The Maxwell current is the current of the same six distributions. One
choice of this current works for all tests, including tests with nonzero
terminal value. -/
theorem kinetic :
    ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 A) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
        (ball center (radius+1+A+1)).indicator (sourceMoment m q L g t)) ∧
      ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) → Transport.Windowed φ center radius →
        Tendsto (fun n => moment (offsetTest (c (z n)) φ) A (f (z n) A)) atTop
          (𝓝 (terminal s b P m q rate A L g G center radius V J H φ)) ∧
        ((∀ i y, φ i (A,y) = 0) → 0 = initialMoment φ G +
          ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) + angularLimit A L g φ rate) +
          streamLimit m q A L g φ center radius V J H) := by
  obtain ⟨J,j,eq,fly⟩ := w.weak_stream r (Ioo_subset_Ico_self a) inc response
  refine ⟨J,j,eq,fun φ h d y => ?_⟩
  have c₁ (i) : ContDiff ℝ 1 (φ i) := (d i).of_le (by norm_num)
  have ang := w.weak_angular p a h d hr sing pd lim
  have v := fly φ c₁ h y
  exact ⟨w.passage_trace r box fuel a h c₁ (init φ h) ang v,
    fun e => w.passage r box fuel a h c₁ e (init φ h) ang v⟩

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
