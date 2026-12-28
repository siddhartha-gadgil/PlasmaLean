/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellTrace

/-! # Physical Maxwell equations from the local phase law -/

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

open Rel.Transfer

variable {τ : ℕ → ℝ} {v : ℕ → ℝ → Total} {S : ℝ} {a : ℕ → Space}
    {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {d : Calibrated} {angle : Fin 6 → ℝ → ℝ} {I : Species.Phase → ℝ}
    {init : Space → Cell} {K : ℝ}

/-- A neutral finite launch supplies the Gauss data. The test radius covers
the neutral launch and reaction support internally. The observation radius
is arbitrary above the phase support. -/
theorem equations (lt : T < S) (w : Sample τ v S L C a s P F z g)
    (fast : s.w.χ = Window.alphaGate) (plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1)
    (sg : Sample.Singular L angle) (mr : ∀ i, Measurable (angle i))
    (dyn : LocalDynamics s d P masses (charges e) angle S L g I Y (fun _ => h₀))
    (loc : ∀ r, MemLp I 2 (Species.ν.restrict (ball 0 r ×ˢ univ)))
    (eq : ∀ᵐ x, ∀ᵐ p ∂Species.μ, I (x,p) = init x p)
    (n : ∀ᵐ x, integralTest (Kinetic.chargeTest e) (init x) = 0)
    (cap : ∀ᵐ x, Kinetic.Supported K (init x))
    (y : ∀ᵐ x, readE (Y x) = 0) (q : ∀ D, IsCompact D → Solenoidal D (firstB Y h₀)) :
    Common.Equations T L e g Y (fun _ => h₀) := by
  obtain ⟨Q,u⟩ := cropped_law w d
  obtain ⟨R₀,p,b⟩ := u.support
  let W := max R₀ K
  have p₁ : L ≤ W := p.trans (le_max_left _ _)
  have p₂ : K ≤ W := le_max_right _ _
  have off : ∀ j x p, p ∉ closedBall (0:Space) W → Q j x p = 0 :=
    fun j x p hp => b j x p (fun h => hp (closedBall_subset_closedBall (le_max_left _ _) h))
  apply equations_of_conserved w.bound y q
  intro b r U D R t k sub en i o h
  have h' : t ∈ Ioo 0 S := ⟨h.1,h.2.trans lt⟩
  have law := Lab.physical (χ := fun _ => 1) (init := init) w k u p₁ sg i h' fast plateau off
    mr dyn sub o h.2.le loc (eq.mono fun _ a _ => a)
  refine tensor_charge (Ioo_subset_Icc_self h') k w.bound p₁ en u off law ?_
  filter_upwards [n,cap] with x nx cx _
  exact probe_neutral nx (cx.mono fun _ hx j =>
    hx (fun h => j (closedBall_subset_closedBall p₂ h)))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
