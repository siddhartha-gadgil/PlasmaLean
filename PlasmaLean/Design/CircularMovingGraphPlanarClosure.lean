/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarKineticLaw

/-! # Total planar energy balance and driven field ceiling -/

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

private theorem cancellation (e L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ)
    (E B : ℝ × ℝ → Space) (z : ℝ × ℝ) (φ a b : ℝ) :
    kineticWork (E z) (current e L g z) (cellsOf L g z) φ a b +
    Line.em (E z) (B z) (current e L g z) φ a b =
      -(energy L g E B z * a + flux L g E B z * b) := by
  unfold kineticWork Line.em energy flux integralTest
  ring

/-- The driven and incoming Maxwell fields together are used in the
Lorentz force. Signed local total energy balance is valid before
replacing the collision power by its upper bound. -/
theorem Tested.energy_balance
    (w : Tested T e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (q : Bounds T C L P u₀ g) (p : 0 ≤ T) (i : Line.Incident W D)
    (h : Line.Partials φ a b) (j : Line.Window T φ) (l : ∀ x, φ T x = 0) :
    let E := Line.electric W (current e L g)
    let B := Line.magnetic W (current e L g)
    Balance T
      (fun z => -(energy L g E B z * a z.1 z.2 + flux L g E B z * b z.1 z.2))
      (fun x => (integralTest weight (u₀ x) + ‖Line.transverse (W x)‖^2/2) * φ 0 x)
      (fun z => sourceMoment d P weight (cellsOf L g z) * φ z.1 z.2) := by
  have k := w.kinetic q h j l
  have m := Line.maxwell_balance p i (J:=current e L g) (q.phase.bounded e L) h j l
  dsimp only
  simp_rw [← fun z => cancellation e L g (Line.electric W (current e L g))
    (Line.magnetic W (current e L g)) z (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2),add_mul]
  refine ⟨k.kinetic.add m.spaceTime,k.initial.add m.initial,k.source,?_⟩
  rw [integral_add k.kinetic m.spaceTime,integral_add k.initial m.initial,k.eq,m.eq]
  ring

/-- Closed total energy law. The initial magnetic contribution and
reaction power are independent of the momentum stopping radius. -/
theorem Tested.energyLaw
    (w : Tested T e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (q : Bounds T C L P u₀ g) (p : 0 ≤ T) (i : Line.Incident W D)
    (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A) :
    EnergyLaw T (A+D^2/2) (3899 * P.rate)
      (energy L g (Line.electric W (current e L g)) (Line.magnetic W (current e L g)))
      (flux L g (Line.electric W (current e L g)) (Line.magnetic W (current e L g))) := by
  intro φ a b r c m t l j
  have h : Line.Partials φ a b := ⟨r,c,m⟩
  obtain ⟨k,ke⟩ := w.kinetic_estimate q p u h j l t
  obtain ⟨v,ve⟩ := Line.maxwell_estimate p i (J:=current e L g) (q.phase.bounded e L)
    h j l (t _ ⟨le_rfl,p⟩)
  dsimp only
  simp_rw [← fun z => cancellation e L g (Line.electric W (current e L g))
    (Line.magnetic W (current e L g)) z (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2)]
  refine ⟨k.add v,?_⟩
  rw [integral_add k v]
  linarith only [ke,ve]

/-- Driven electric and magnetic fields of the actual planar problem,
with the same reaction data and the same distribution in both equations. -/
theorem Tested.driven
    (w : Tested T e L d P ν (Line.electric W (current e L g))
      (Line.magnetic W (current e L g)) u₀ g)
    (q : Bounds T C L P u₀ g) (p : 0 ≤ T) (i : Line.Incident W D)
    (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A)
    (n : ∀ᵐ x, integralTest (chargeTest e) (u₀ x) = 0) :
    ∀ᵐ x, ‖Line.electric 0 (current e L g) (T,x)‖ ≤ ceiling e (A+D^2/2) (3899*P.rate) T ∧
      ‖Line.magnetic 0 (current e L g) (T,x)‖ ≤ ceiling e (A+D^2/2) (3899*P.rate) T := by
  have k (x : ℝ) := Line.driven_modes (current e L g) (T,x)
  exact field p q.phase (w.energyLaw q p i u) (w.chargeLaw q n)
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
