/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyLabMove

/-! # The physical three-dimensional signed kinetic law from local dynamics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Lab
open Column Rel.Kernel Rel.Kernel.Local.Reaction Rel.Transfer Sample Transport

variable {S T t L C R e r : ℝ} {g Q : SpaceSlots} {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {a : ℕ → Space} {s : Sensors} {P : Parameters} {F : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {z : ℕ → ℕ} {d : Calibrated} {D : Set Space} {b : Space}
    {rate : Fin 6 → ℝ → ℝ} {U : Spacetime → Values} {ψ : ℝ × Space → ℝ}
    {j : Species.Momentum → ℝ} {χ : Space → ℝ} {init : Space → Cell}
    {H : Space → Space} {Y : Space → MaxwellGroup.Fiber} {G : Species.Phase → ℝ}
    {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}


variable (w : Sample τ f S L C a s P F z g) (c : IsCompact D)
    (u : Law S L s P d (cropped L g) Q) (pr : L ≤ R)
    (sg : Sample.Singular L rate) (i : Integrable U (region t D))

include w c u pr sg i

theorem combine (l : Localized t D χ j ψ) (e : ℝ) :
    let φ := Column.tensor ψ j
    let E := equation masses rate (slots (cropped L g)) (slots Q) (forcePart e L g U) φ
    (∀ k, Integrable (E k) (phaseMeasure t R D)) ∧
    amount t R D E = amount t R D (movePart e L g U φ) + amount t R D (spinPart L g rate φ) +
      amount t R D (lawPart Q φ) := by
  intro φ E
  have a (k) := move_int l c w.bound e L R k i
  have b := spin_int l c w.bound sg pr
  have y := law_int l c u R
  constructor
  · intro k
    exact (((a k).add (b k)).add (y k)).congr (ae_of_all _ fun z => (parts ..).symm)
  simp only [amount,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [E,parts]
  erw [integral_add ((a k).add (b k)) (y k),integral_add (a k) (b k)]

theorem physical (lt : t ∈ Ioo 0 S)
    (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (plateau : ∀ y ∈ closedBall (0:Space) L, s.v.χ y = 1)
    (o : ∀ h y p, p ∉ closedBall (0:Space) R → Q h y p = 0)
    (mr : ∀ i, Measurable (rate i))
    (dyn : LocalDynamics s d P masses (charges e) rate S L g G Y H)
    (b₀ : D ⊆ ball b r) (onBall : FieldOn T L e g Y H b r U) (p : t ≤ T)
    (loc : ∀ r, MemLp G 2 (Species.ν.restrict (ball 0 r ×ˢ univ)))
    (eq : ∀ᵐ x, x ∈ D ∩ Function.support χ → ∀ᵐ v ∂Species.μ, G (x,v) = init x v) :
    TensorLaw t R D masses rate (slots (cropped L g)) (slots Q) (forcePart e L g U) χ init := by
  intro j hj ψ s k a g₁
  have l : Localized t D χ j ψ := ⟨hj,s,k,a,g₁⟩
  obtain ⟨m,h⟩ := combine w c u pr sg i l e
  refine ⟨m,h.trans ?_⟩
  obtain ⟨ρ,pos,y⟩ := Transport.windowed l.valid.supp 0
  obtain ⟨V,J,v,q⟩ := dyn.balance t lt 0 ρ pos
  have r := q _ ⟨l.valid,l.diff,y⟩ (fun i x => tensor_terminal l.terminal i x.1 x.2)
  rw [Sample.terminal,l.initial lt.1.le loc eq] at r
  rw [move_amount w l c lt pr i b₀ onBall p v y,
    spin_amount w l c lt.2.le pr sg mr,law_amount w l c lt fast plateau u o]
  linarith only [r]

end Lab

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
