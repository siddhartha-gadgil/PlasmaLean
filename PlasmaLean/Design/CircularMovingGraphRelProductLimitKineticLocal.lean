/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitKinetic

/-! # Identification of the weak equation at almost every endpoint -/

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

include r box fuel w sing pd lim init

/-- Outside one common null set of endpoint times, the full balance
uses the actual distribution at the endpoint. For a given ball a single
Maxwell current works simultaneously for every supported test. -/
theorem kinetic_ae :
    ∀ᵐ A ∂volume.restrict (Ioc 0 S), ∀ center radius V H,
      Transport.Background (D ∘ z) (c ∘ z) center radius A H →
      Response p k u c z center radius A V (sourceMoment m q L g) →
      ∃ J : ℝ → MaxwellGroup.State, IntegrableOn J (Ioc 0 A) ∧
        (∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
          (ball center (radius+1+A+1)).indicator (sourceMoment m q L g t)) ∧
        ∀ φ, Test φ → (∀ i, ContDiff ℝ 2 (φ i)) → Transport.Windowed φ center radius →
          phaseMoment L g φ A = initialMoment φ G +
            ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) + angularLimit A L g φ rate) +
            streamLimit m q A L g φ center radius V J H := by
  have p : ∀ᵐ t ∂volume, t ≠ S := by simp [ae_iff]
  filter_upwards [w.phase_trace,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae p]
    with A t ha n
  intro center radius V H inc response
  have a : A ∈ Ioo 0 S := ⟨ha.1,lt_of_le_of_ne ha.2 n⟩
  obtain ⟨J,j,eq,y⟩ := w.kinetic r box fuel sing pd lim init a inc response
  exact ⟨J,j,eq,fun φ h d v => tendsto_nhds_unique (t φ h) (y φ h d v).1⟩

/-- The Maxwell extensions in the local energy space need only be
specified on the backward enlargement of the chosen observation ball.
This permits bulk, planar and exterior limits, including nonintegrable
spatial backgrounds. -/
theorem kinetic_local {Y : Space → MaxwellGroup.Fiber}
    (inc : ∀ center radius, 0 < radius →
      Transport.Background (D ∘ z) (c ∘ z) center radius A H)
    (response : ∀ center radius, 0 < radius →
      ∃ V : MaxwellGroup.State, (∀ᵐ x, x ∈ ball center (radius+1+A) → V x = Y x) ∧
        Response p k u c z center radius A V (sourceMoment m q L g))
    (ha : A ∈ Ioo 0 S) (center : Space) (h : Test φ) (d : ∀ i, ContDiff ℝ 2 (φ i)) :
    ∃ (radius : ℝ) (V : MaxwellGroup.State) (J : ℝ → MaxwellGroup.State),
      0 < radius ∧ Transport.Windowed φ center radius ∧
      (∀ᵐ x, x ∈ ball center (radius+1+A) → V x = Y x) ∧
      IntegrableOn J (Ioc 0 A) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 A), ⇑(J t) =ᵐ[volume]
        (ball center (radius+1+A+1)).indicator (sourceMoment m q L g t)) ∧
      Tendsto (fun n => moment (offsetTest (c (z n)) φ) A (f (z n) A)) atTop
        (𝓝 (terminal s b P m q rate A L g G center radius V J H φ)) ∧
      ((∀ i y, φ i (A,y) = 0) → 0 = initialMoment φ G +
        ((∫ t in (0:ℝ)..A, lawMoment s b P L g φ t) + angularLimit A L g φ rate) +
        streamLimit m q A L g φ center radius V J H) := by
  obtain ⟨radius,pos,v⟩ := Transport.windowed h.supp center
  obtain ⟨V,e,y⟩ := response center radius pos
  obtain ⟨J,j,eq,w⟩ := w.kinetic r box fuel sing pd lim init ha (inc center radius pos) y
  exact ⟨radius,V,J,pos,v,e,j,eq,w φ h d v⟩

end Sample

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
