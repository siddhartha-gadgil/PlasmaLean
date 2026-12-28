/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalOperation

/-! # Pointwise magnetic launch on the actual SI representative -/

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


/-- The physical launch datum is fixed at every point before integrating
or restricting to a lower dimensional surface. -/
def MeteredRun.Canonical (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) : Prop :=
  r.system.E 0 = 0 ∧ r.system.B 0 = magneticUnit ε • (v.field H ∘ Dilation.back (SI.light*Λ))

/-- In particular this holds along every marked loop and every embedded
torus. There is no hypothesis of absolute continuity on the test map. -/
theorem MeteredRun.Canonical.restrict
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol} (d : r.Canonical)
    {Z : Type*} (f : Z → Space) (z : Z) :
    r.system.E 0 (f z) = 0 ∧ r.system.B 0 (f z) =
      magneticUnit ε • v.field H (Dilation.back (SI.light*Λ) (f z)) := by
  rw [d.1,d.2]
  exact ⟨rfl,rfl⟩

/-- The electromagnetic equations, winding and marked transform now refer
to the initial field of the very system used in the measurements. -/
theorem MeteredRun.Canonical.magnetic_launch {n : ℕ} {m : Fin n → Mount} {ρ : ℝ}
    {amps : Fin n → ℝ} {π₀ : Space → ℝ} {poly : Poly} {u₁ u₂ : InteriorSeed poly}
    {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol} (d : r.Canonical)
    (he : 0 < ε) (pl : 0 < Λ)
    (h : SpatialFamily m ρ pulsePermeability amps K π₀ (v.field H))
    (eq : H = volumeField pulsePermeability (totalCurrent m ρ amps))
    (k : u₁.PulsePair u₂ (v.field H) (core v.R v.z)) :
    let d := magneticUnit ε
    let L₀ := SI.light * Λ
    let M := fun i => (m i).dilate (mul_pos light_pos pl)
    let I := fun i => L₀ / d * amps i
    let J := totalCurrent M (L₀*ρ) I
    r.system.E 0 = 0 ∧
    BoundedWinding (permeability ε) J ∧
    volumeField (permeability ε) J = d • (H ∘ Dilation.back L₀) ∧
    Equilibrium (⋃ i, (M i).tube (L₀*ρ))ᶜ (permeability ε) (π₀ ∘ Dilation.back L₀) (r.system.B 0) ∧
    ∃ A a D b, u₁.RealizedTorus (v.field H) A a ∧ u₂.RealizedTorus (v.field H) D b ∧
      core A a ⊂ core D b ∧ closure (core D b) ⊆ core v.R v.z ∧
      ∀ φ ψ : ℝ, EmbeddedCurrentFreeTransform (permeability ε) (r.system.B 0)
        {⟨L₀ • A,L₀ • a,u₁.ι,φ⟩,⟨L₀ • D,L₀ • b,u₂.ι,ψ⟩} 0 (1/3) := by
  rw [d.2]
  exact ⟨d.1,(r.magnetic_launch he pl h eq k).2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
