/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStability

/-! # Physical current and protected tori for a single metered launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

/-- The same SI representative supplies the zero-electric-field initial trace
in the vessel, a weak equilibrium off the conductors and two C1 surfaces.
The surface and equilibrium statements use the chosen magnetic representative,
since changes on a null set need not preserve field-line equations. -/
theorem MeteredRun.magnetic_launch {n : ℕ} {m : Fin n → Mount} {ρ : ℝ}
    {amps : Fin n → ℝ} {π₀ : Space → ℝ} {poly : Poly} {u₁ u₂ : InteriorSeed poly}
    (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (he : 0 < ε) (pl : 0 < Λ)
    (h : SpatialFamily m ρ pulsePermeability amps K π₀ (v.field H))
    (eq : H = volumeField pulsePermeability (totalCurrent m ρ amps))
    (k : u₁.PulsePair u₂ (v.field H) (core v.R v.z)) :
    let d := magneticUnit ε
    let L₀ := SI.light * Λ
    let M := fun i => (m i).dilate (mul_pos light_pos pl)
    let I := fun i => L₀ / d * amps i
    let J := totalCurrent M (L₀*ρ) I
    let B := d • (v.field H ∘ Dilation.back L₀)
    (∀ᵐ z ∂volume, Dilation.back L₀ z ∈ W → r.system.E 0 z = 0 ∧ r.system.B 0 z = B z) ∧
    BoundedWinding (permeability ε) J ∧
    volumeField (permeability ε) J = d • (H ∘ Dilation.back L₀) ∧
    Equilibrium (⋃ i, (M i).tube (L₀*ρ))ᶜ (permeability ε) (π₀ ∘ Dilation.back L₀) B ∧
    ∃ A a D b, u₁.RealizedTorus (v.field H) A a ∧ u₂.RealizedTorus (v.field H) D b ∧
      core A a ⊂ core D b ∧ closure (core D b) ⊆ core v.R v.z ∧
      ∀ φ ψ : ℝ, EmbeddedCurrentFreeTransform (permeability ε) B
        {⟨L₀ • A,L₀ • a,u₁.ι,φ⟩,⟨L₀ • D,L₀ • b,u₂.ι,ψ⟩} 0 (1/3) := by
  obtain ⟨_,_,_,_,bd,_,_,field,bal⟩ := Amplitude.family h he pl
  obtain ⟨A,a,D,b,u,w,_,_,_,_,_,p,z,t,_⟩ := k
  rw [← eq] at field
  refine ⟨r.initial,bd,field,bal,A,a,D,b,u,w,p,z,fun φ ψ => ?_⟩
  exact Amplitude.transform (fun μ hμ => dilate_transform (t μ φ ψ hμ) (mul_pos light_pos pl)) he

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
