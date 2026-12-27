/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarTested

/-! # Charge neutrality and kinetic energy from the raw weak equation -/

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

variable {T e L C A : ℝ} {d : Calibrated} {P : Parameters} {ν : Fin 6 → Space → ℝ}
    {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell} {g : Fin 6 → ℝ × ℝ → Space → ℝ}
    {φ a b : ℝ → ℝ → ℝ}

/-- The normal current has a distributional primitive given by the
charge density. The only launch hypothesis is neutrality a.e. -/
theorem Tested.chargeLaw (w : Tested T e L d P ν E B u₀ g) (q : Bounds T C L P u₀ g)
    (n : ∀ᵐ x, integralTest (chargeTest e) (u₀ x) = 0) :
    ChargeLaw T (charge e L g) (fun z => current e L g z 2) := by
  intro φ a b r i j h k
  let f := fun z : ℝ × ℝ => charge e L g z * a z.1 z.2 + current e L g z 2 * b z.1 z.2
  have v := w.moment q (chargeTest e) (fun R => charge_probe R e) f
    (fun _ l z s => charge_transport e (E z) (B z) ν s l _ _ _) ⟨r,i,j⟩ k h
  have d₀ : (fun x => integralTest (chargeTest e) (u₀ x) * φ 0 x) =ᵐ[volume] 0 := by
    filter_upwards [n] with x t
    rw [t,zero_mul,Pi.zero_apply]
  have ds : (fun z => sourceMoment d P (chargeTest e) (cellsOf L g z) * φ z.1 z.2) =ᵐ[slab T] 0 := by
    filter_upwards [q.packed] with z m
    rw [show sourceMoment d P (chargeTest e) (cellsOf L g z) = 0 from
      (m.source d e).1,zero_mul,Pi.zero_apply]
  have u := v.eq
  rw [integral_congr_ae d₀,integral_congr_ae ds,integral_neg] at u
  change Integrable f (slab T) ∧ (∫ z, f z ∂slab T) = 0
  refine ⟨?_,by simpa using u⟩
  simpa using v.kinetic.neg

/-- Particle contribution to the energy test. Work with the electric
field retains its sign prior to adding Maxwell's contribution. -/
def kineticWork (E J : Space) (u : Cell) (φ a b : ℝ) :=
  -(integralTest weight u * a + integralTest (fun y => velocity y 2 * weight y) u * b +
    ⟪E,J⟫ * φ)

theorem Tested.kinetic (w : Tested T e L d P ν E B u₀ g) (q : Bounds T C L P u₀ g)
    (h : Line.Partials φ a b) (j : Line.Window T φ) (l : ∀ x, φ T x = 0) :
    Balance T
      (fun z => kineticWork (E z) (current e L g z) (cellsOf L g z)
        (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2))
      (fun x => integralTest weight (u₀ x) * φ 0 x)
      (fun z => sourceMoment d P weight (cellsOf L g z) * φ z.1 z.2) :=
  w.moment q weight weight_probe
    (fun z => integralTest weight (cellsOf L g z) * a z.1 z.2 +
      integralTest (fun y => velocity y 2 * weight y) (cellsOf L g z) * b z.1 z.2 +
      ⟪E z,current e L g z⟫ * φ z.1 z.2)
    (fun _ r z s => weight_transport e (E z) (B z) ν s r _ _ _) h j l

/-- All constants on the right are independent of the approximate momentum
radius and the total phase ceiling. -/
theorem Tested.kinetic_estimate (w : Tested T e L d P ν E B u₀ g) (q : Bounds T C L P u₀ g)
    (p : 0 ≤ T) (u : ∀ᵐ x, integralTest weight (u₀ x) ≤ A)
    (h : Line.Partials φ a b) (j : Line.Window T φ) (l : ∀ x, φ T x = 0)
    (t : ∀ s ∈ Icc 0 T, ∀ x, 0 ≤ φ s x) :
    let k := fun z : ℝ × ℝ => kineticWork (E z) (current e L g z) (cellsOf L g z)
      (φ z.1 z.2) (a z.1 z.2) (b z.1 z.2)
    Integrable k (slab T) ∧ (∫ z, k z ∂slab T) ≤ A * (∫ x, φ 0 x) +
      3899 * P.rate * ∫ s in Ioc 0 T, ∫ x, φ s x := by
  have v := w.kinetic q h j l
  refine ⟨v.kinetic,?_⟩
  dsimp only
  rw [v.eq]
  apply add_le_add
  · rw [← integral_const_mul]
    apply integral_mono_ae v.initial ((j.initial p h.cont).const_mul A)
    filter_upwards [u] with x k
    exact mul_le_mul_of_nonneg_right k (t 0 ⟨le_rfl,p⟩ x)
  have m := j.integrable h.cont
  have eq : (∫ z, Function.uncurry φ z ∂slab T) = ∫ s in Ioc 0 T, ∫ x, φ s x :=
    integral_prod _ m
  rw [← eq,← integral_const_mul]
  apply integral_mono_ae v.source (m.const_mul (3899 * P.rate))
  filter_upwards [q.packed,Line.slab_interior T] with z m hz
  exact mul_le_mul_of_nonneg_right (m.source d e).2 (t _ (Ioo_subset_Icc_self hz) _)

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
