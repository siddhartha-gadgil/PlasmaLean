/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitKineticLocal
public import PlasmaLean.Design.CircularMovingGraphRelCapTransportMoving

/-! # Local evolution of the six-species limit and its Maxwell field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

open Sample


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


/-- Local Maxwell data for a ball observed up to time A. The launch and current
may have infinite energy on the full space. Only the indicated restrictions
enter the equation in the ball. -/
structure FieldData (m q : Fin 6 → ℝ) (A L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (Y : Space → Fiber) (center : Space) (radius : ℝ) (V : MaxwellGroup.State)
    (J : ℝ → MaxwellGroup.State) : Prop where
  launch : ∀ᵐ x, x ∈ ball center (radius+1+A) → V x = Y x
  timeInt : IntegrableOn J (Ioc 0 A)
  current : ∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
    (ball center (radius+1+A+1)).indicator (sourceMoment m q L g t)

def LocalTest (φ : Weight) (center : Space) (radius : ℝ) :=
  Test φ ∧ (∀ i, ContDiff ℝ 2 (φ i)) ∧ Transport.Windowed φ center radius

/-- The six phase densities drive the field used for all compact tests on
the same ball. Almost every terminal slice represents the limiting trace.
Every earlier interval admits all tests vanishing at its upper endpoint. -/
structure LocalDynamics (s : Sensors) (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (S L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (G : Species.Phase → ℝ)
    (Y : Space → Fiber) (H : Space → Space) : Prop where
  measurable : ∀ i, Measurable (Function.uncurry (g i))
  density : AEStronglyMeasurable (cellsOf L g) (volume.restrict (slab S))
  stopped : ∀ᵐ x ∂volume.restrict (slab S), StoppedCell P s L (cellsOf L g x)
  balance : ∀ A ∈ Ioo 0 S, ∀ center radius, 0 < radius →
    ∃ V J, FieldData m q A L g Y center radius V J ∧
      ∀ φ, LocalTest φ center radius → (∀ i y, φ i (A,y) = 0) →
        0 = terminal s b P m q rate A L g G center radius V J H φ
  trace : ∀ᵐ A ∂volume.restrict (Ioc 0 S), ∀ center radius, 0 < radius →
    ∃ V J, FieldData m q A L g Y center radius V J ∧
      ∀ φ, LocalTest φ center radius →
        phaseMoment L g φ A = terminal s b P m q rate A L g G center radius V J H φ

variable (r : ∀ n, Mild.Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) (R n)
      (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T n*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)


variable (w : Sample T f S L C c s P F z g)
    {G : Species.Phase → ℝ} {center : Space} {radius : ℝ}
    {V : MaxwellGroup.State} {H : Space → Space}
    (sing : Singular L rate) (pd : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (init : ∀ φ, Test φ → Tendsto (fun n => moment (offsetTest (c (z n)) φ) 0 (x₀ (z n)))
      atTop (𝓝 (initialMoment φ G)))


include r box fuel w sing pd lim init

theorem Sample.dynamics {Y : Space → Fiber}
    (inc : ∀ A ∈ Ioo 0 S, ∀ center radius, 0 < radius →
      Transport.Background (D ∘ z) (c ∘ z) center radius A H)
    (response : ∀ A ∈ Ioo 0 S, ∀ center radius, 0 < radius →
      ∃ V : MaxwellGroup.State, (∀ᵐ x, x ∈ ball center (radius+1+A) → V x = Y x) ∧
        Response p k u c z center radius A V (sourceMoment m q L g)) :
    LocalDynamics s b P m q rate S L g G Y H := by
  refine ⟨w.observations.meas,w.regional.limit,w.regional.cells.mono fun _ h => h.limit,?_,?_⟩
  · intro A a center radius pr
    obtain ⟨V,v,e⟩ := response A a center radius pr
    obtain ⟨J,j,h,t⟩ := w.kinetic r box fuel sing pd lim init a (inc A a center radius pr) e
    exact ⟨V,J,⟨v,j,h⟩,fun φ i => (t φ i.1 i.2.1 i.2.2).2⟩
  have p : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [w.kinetic_ae r box fuel sing pd lim init,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae p] with A h l n
  have a : A ∈ Ioo 0 S := ⟨l.1,lt_of_le_of_ne l.2 n⟩
  intro center radius pr
  obtain ⟨V,v,e⟩ := response A a center radius pr
  obtain ⟨J,j,y,t⟩ := h center radius V H (inc A a center radius pr) e
  exact ⟨V,J,⟨v,j,y⟩,fun φ i => t φ i.1 i.2.1 i.2.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
