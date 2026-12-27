/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarWork

/-! # Weak planar kinetic equation on smooth product tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
open Bath.Burn.Rel Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species
open Bath.Burn.Rel.Kernel.Local.Reaction
open Bath.Burn.Rel.Mild
open Average (V)
open scoped ENNReal
open Transfer
namespace Kinetic

/-- A weak identity on the open time strip with launch trace and source.
Each integral is finite. No trace of the phase density on a ray is used. -/
structure Balance (T : ℝ) (k : ℝ × ℝ → ℝ) (i : ℝ → ℝ) (s : ℝ × ℝ → ℝ) : Prop where
  kinetic : Integrable k (slab T)
  initial : Integrable i
  source : Integrable s (slab T)
  eq : (∫ z, k z ∂slab T) = (∫ x, i x) + (∫ z, s z ∂slab T)

theorem Balance.congr {T : ℝ} {k s k' s' : ℝ × ℝ → ℝ} {i i' : ℝ → ℝ}
    (v : Balance T k i s) (a : k =ᵐ[slab T] k') (b : i =ᵐ[volume] i') (c : s =ᵐ[slab T] s') :
    Balance T k' i' s' := by
  refine ⟨v.kinetic.congr a,v.initial.congr b,v.source.congr c,?_⟩
  rw [← integral_congr_ae a,← integral_congr_ae b,← integral_congr_ae c,v.eq]

def sourceMoment (d : Calibrated) (P : Parameters) (f : Species.Momentum → ℝ) (u : Cell) :=
  ∫ y, rawLaw d P u y * f y ∂Species.μ

/-- One-dimensional weak equation with full three-dimensional momenta.
The scalar factor is C¹, compact in the spatial direction during the
pulse and vanishes at its endpoint. The collision source has the physical
gate, the exact two-body gain and the calibrated replacement laws. -/
def Tested (T e L : ℝ) (d : Calibrated) (P : Parameters) (ν : Fin 6 → Space → ℝ)
    (E B : ℝ × ℝ → Space) (u₀ : ℝ → Cell) (g : Fin 6 → ℝ × ℝ → Space → ℝ) : Prop :=
  ∀ f : Species.Momentum → ℝ, Probe f → ∀ φ a b : ℝ → ℝ → ℝ,
    Line.Partials φ a b → Line.Window T φ → (∀ x, φ T x = 0) →
    Balance T
      (fun z => -transport f e (E z) (B z) ν (cellsOf L g z) (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2))
      (fun x => integralTest f (u₀ x) * φ 0 x)
      (fun z => sourceMoment d P f (cellsOf L g z) * φ z.1 z.2)

variable {T e L C : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {φ a b : ℝ → ℝ → ℝ}

/-- The support assumptions refer to initial particles and surviving fuels.
Other species may have any phase ceiling independent of that of the fuels. -/
structure Bounds (T C L : ℝ) (P : Parameters) (u₀ : ℝ → Cell)
    (g : Fin 6 → ℝ × ℝ → Space → ℝ) : Prop where
  phase : PhaseBox C g
  fuel : ∀ᵐ z ∂slab T, Ceiling fuels P.A (cellsOf L g z)
  launch : ∀ᵐ x, Supported L (u₀ x)

theorem Bounds.packed (b : Bounds T C L P u₀ g) :
    ∀ᵐ z ∂slab T, Packed P C L (cellsOf L g z) :=
  b.fuel.mono fun _ h => b.phase.pack h

/-- Removing the outer cutoff in a single moment identity. The sole
generator computation required is its action on the fixed input ball. -/
theorem Tested.moment (w : Tested T e L d P ν E B u₀ g) (q : Bounds T C L P u₀ g)
    (f : Species.Momentum → ℝ) (p : ∀ R, Probe (truncate R f))
    (k : ℝ × ℝ → ℝ)
    (v : ∀ R, L ≤ R → ∀ z, Supported L (cellsOf L g z) →
      transport (truncate R f) e (E z) (B z) ν (cellsOf L g z) (φ z.1 z.2) (a z.1 z.2)
        (b z.1 z.2) = k z)
    (h : Line.Partials φ a b) (j : Line.Window T φ) (l : ∀ x, φ T x = 0) :
    Balance T (fun z => -k z) (fun x => integralTest f (u₀ x) * φ 0 x)
      (fun z => sourceMoment d P f (cellsOf L g z) * φ z.1 z.2) := by
  have c : 0 ≤ C := le_trans ((q.phase 0).2 0 0).1 ((q.phase 0).2 0 0).2
  obtain ⟨R,r,s⟩ := raw_support P C L c d
  apply (w _ (p R) φ a b h j l).congr
  · filter_upwards [q.packed] with z m
    rw [v R r z m.support]
  · filter_upwards [q.launch] with x m
    rw [m.truncate_eq r]
  filter_upwards [q.packed] with z m
  congr 1
  apply integral_congr_ae
  filter_upwards [s _ m] with y a
  by_cases i : y.2 ∈ closedBall (0:Space) R
  · rw [truncate_eq _ i]
  simp [a i]

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
