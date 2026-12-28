/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellGauss

/-! # The physical Maxwell solution on a local observation cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t T C e L R r : ℝ} {g : SpaceSlots} {D : Set Space} {b h₀ : Space}
    {Y : Space → MaxwellGroup.Fiber} {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}
    {U : Spacetime → Values}

def Charge (t R e L : ℝ) (D : Set Space) (g : SpaceSlots) :=
  Conserved t D (densityOf (charges e) R (slots (cropped L g)))
    (currentOf masses (charges e) R (slots (cropped L g)))

theorem Charge.radius {W : ℝ} (u : Charge t W e L D g) (a : L ≤ W) (l : L ≤ R) :
    Charge t R e L D g := by
  have z (i) (x : Spacetime) (p) (h : p ∉ closedBall (0:Space) L) :
      slots (cropped L g) i (x,p) = 0 := indicator_of_notMem h _
  obtain ⟨r,s⟩ := Plane.enlarge l z masses (charges e)
  obtain ⟨v,w⟩ := Plane.enlarge a z masses (charges e)
  unfold Charge at u ⊢
  rw [r,s,← v,← w]
  exact u

/-- The source cap can exceed the momentum radius used to evaluate the
charge and current. Only the particle support matters for the latter. -/
theorem tensor_charge {S W : ℝ} {s : Rel.Transfer.Sensors} {P : Parameters}
    {d : Calibrated} {Q : SpaceSlots} {rate : Fin 6 → ℝ → ℝ}
    {G : Slots Space} {init : Space → Cell}
    (ht : t ∈ Icc 0 S) (k : IsCompact D)
    (l : ∀ i, LimitBox C (g i)) (a : L ≤ W) (en : L ≤ R)
    (y : Law S L s P d (cropped L g) Q)
    (off : ∀ i z p, p ∉ closedBall (0:Space) W → Q i z p = 0)
    (h : TensorLaw t W D masses rate (slots (cropped L g)) (slots Q) G (fun _ => 1) init)
    (n : ∀ᵐ x, x ∈ D → integralTest (probe W e) (init x) = 0) :
    Charge t R e L D g :=
  Charge.radius (W := W)
    (conservation ht.1 masses_pos (finite_phase k l t L W) (source_finite k y t W)
      (source_neutral y off ht.2 e) h n) a en

theorem solution (ht : t ∈ Icc 0 T) (k : IsCompact D) (z : D ⊆ ball b r)
    (a : FieldData masses (charges e) T L g Y b r V J)
    (o : Lab.FieldOn T L e g Y (fun _ => h₀) b r U)
    (i : Integrable U (tube t D)) (l : ∀ i, LimitBox C (g i)) (en : L ≤ R)
    (n : ∀ᵐ x, x ∈ D → readE (Y x) = 0) (q : Solenoidal D (firstB Y h₀))
    (h : Charge t R e L D g) :
    Maxwell.Solution t R D masses (charges e) (slots (cropped L g))
      (Transport.electric ∘ U) (Transport.magnetic ∘ U) 0 (firstB Y h₀)
      (lastE V J t) (lastB V J h₀ t) := by
  have f := finite_phase k l t L R
  have j := integrals ht k z a i h₀
  obtain ⟨u,v⟩ := represents ht k z a o n l en
  exact ⟨f,j,⟨u.evolution electric_sign ht.1 k j.ele j.mag (current_int f masses_pos _),
    v.evolution magnetic_sign ht.1 k j.mag j.ele.neg (integrable_zero _ _ _),
    u.gauss electric_sign ht.1 k (zero_solenoidal _) h j.ele (density_int f _),
    v.gauss magnetic_sign ht.1 k q (zero_conserved _ _) j.mag (integrable_zero _ _ _)⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
