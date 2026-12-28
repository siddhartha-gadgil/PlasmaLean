/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarAllFields

/-! # Removing a constant magnetic background from the planar energy -/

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

variable {T e L C A D : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {W : ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {φ a b : ℝ → ℝ → ℝ}


/-- Subtracting a constant magnetic field from the launch preserves the
electric history of a fixed current. -/
theorem offset_electric (W : ℝ → Space) (b : Space) (J : ℝ × ℝ → Space) :
    Line.electric (fun x => W x - b) J = Line.electric W J := by
  funext z
  ext i
  fin_cases i <;>
    simp [Line.electric,Line.recoverE,Line.p₀,Line.m₀,Line.p₁,Line.m₁,Line.mode] <;> ring

theorem offset_magnetic (W : ℝ → Space) (b : Space) (J : ℝ × ℝ → Space) (z : ℝ × ℝ) :
    Line.magnetic (fun x => W x - b) J z = Line.magnetic W J z - Line.transverse b := by
  ext i
  fin_cases i <;>
    simp [Line.magnetic,Line.recoverB,Line.p₀,Line.m₀,Line.p₁,Line.m₁,
      Line.mode,Line.transverse] <;> ring

private theorem offset_cancellation (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ)
    (E B : ℝ × ℝ → Space) (z : ℝ × ℝ) (φ a b : ℝ) :
    kineticWork (E z) (current e L g z) (cellsOf L g z) φ a b +
    Line.em (E z) (B z) (current e L g z) φ a b =
      -(energy L g E B z * a + flux L g E B z * b) := by
  unfold kineticWork Line.em energy flux integralTest
  ring



/-- The incident bound is needed only relative to a common constant.
The full magnetic field remains in the kinetic equation. -/
theorem Tested.offset_energy
    (w : Tested T e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (b₀ : Space) (q : Bounds T C L P u₀ g) (p : 0 ≤ T) (i : Line.Incident (fun x => W x - b₀) D)
    (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A) :
    EnergyLaw T (A+D^2/2) (3899 * P.rate)
      (energy L g (Line.electric (fun x => W x - b₀) (current e L g))
        (Line.magnetic (fun x => W x - b₀) (current e L g)))
      (flux L g (Line.electric (fun x => W x - b₀) (current e L g))
        (Line.magnetic (fun x => W x - b₀) (current e L g))) := by
  rw [← offset_electric W b₀] at w
  intro φ a b r c m t l j
  have h : Line.Partials φ a b := ⟨r,c,m⟩
  obtain ⟨k,ke⟩ := w.kinetic_estimate q p u h j l t
  obtain ⟨v,ve⟩ := Line.maxwell_estimate p i (J:=current e L g) (q.phase.bounded e L)
    h j l (t _ ⟨le_rfl,p⟩)
  dsimp only
  simp_rw [← fun z => offset_cancellation e L g
    (Line.electric (fun x => W x - b₀) (current e L g))
    (Line.magnetic (fun x => W x - b₀) (current e L g)) z (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2)]
  refine ⟨k.add v,?_⟩
  rw [integral_add k v]
  linarith only [ke,ve]

/-- Driven electric and magnetic fields of the actual planar problem,
with the same reaction data and the same distribution in both equations. -/
theorem Tested.offset_driven
    (w : Tested T e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (b₀ : Space) (q : Bounds T C L P u₀ g) (p : 0 ≤ T) (i : Line.Incident (fun x => W x - b₀) D)
    (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A)
    (n : ∀ᵐ x, integralTest (chargeTest e) (u₀ x) = 0) :
    ∀ᵐ x, ‖Line.electric 0 (current e L g) (T,x)‖ ≤ ceiling e (A+D^2/2) (3899*P.rate) T ∧
      ‖Line.magnetic 0 (current e L g) (T,x)‖ ≤ ceiling e (A+D^2/2) (3899*P.rate) T := by
  have k (x : ℝ) := Line.driven_modes (current e L g) (T,x)
  exact field p q.phase (w.offset_energy b₀ q p i u) (w.chargeLaw q n)
    (fun x => Line.electric 0 (current e L g) (T,x))
    (fun x => Line.magnetic 0 (current e L g) (T,x))
    (q.phase.wave p (fun x => (k x).1))
    (q.phase.wave p (fun x => (k x).2.1))
    (q.phase.wave p (fun x => (k x).2.2.1))
    (q.phase.wave p (fun x => (k x).2.2.2.1))
    (q.phase.wave p (fun x => (k x).2.2.2.2.1))
    (ae_of_all _ (fun x => (k x).2.2.2.2.2))


end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
