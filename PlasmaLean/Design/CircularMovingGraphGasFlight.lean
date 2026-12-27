/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphEntropyStep

/-! # Repeated common-voltage flights with mass-preserving velocity updates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q T b h : ℝ}
  {K : ℝ × ℝ → Space} {U : Set Space} {A : Set (ℝ × ℝ)}
  {N : ℝ × ℝ → Space} {J : ℝ × ℝ → ℝ} {w : ExitChart U K A}


variable {ι : Type} [Fintype ι] {M Q b₀ : ι → ℝ}

/-- States for which every signed wall and bulk term can be integrated. -/
abbrev GasState (U : Set Space) (T : ℝ) (b₀ M : ι → ℝ) :=
  {f : ι → PhasePoint → ℝ // ∀ i, FiniteGas U T (b₀ i) (M i) (f i)}

def gasMass (U : Set Space) (f : PhasePoint → ℝ) :=
  ∫ x in launch U, f x ∂phaseVolume

/-- A velocity update keeps total masses and the modal charge. The
dissipation is evaluated on its input. -/
structure VelocityUpdate (ψ : Space → V) (U : Set Space) (T : ℝ) (b₀ M Q : ι → ℝ) where
  apply : GasState U T b₀ M → GasState U T b₀ M
  drop : GasState U T b₀ M → ℝ
  positive : ∀ g, 0 ≤ drop g
  mass : ∀ g i, gasMass U ((apply g).val i) = gasMass U (g.val i)
  charge : ∀ g, totalMoment ψ U Q (apply g).val = totalMoment ψ U Q g.val
  decrease : ∀ g, totalFree ψ U T b₀ M Q (apply g).val + drop g ≤ totalFree ψ U T b₀ M Q g.val

def unchanged (ψ : Space → V) (U : Set Space) (T : ℝ) (b₀ M Q : ι → ℝ) :
    VelocityUpdate ψ U T b₀ M Q :=
  ⟨id,fun _ => 0,fun _ => le_rfl,fun _ _ => rfl,fun _ => rfl,fun _ => le_of_eq (add_zero _)⟩

/-- A single absorbing flight with the data needed for iteration. -/
structure GasFlight (B : Space → Space) (ψ : Space → V) (U : Set Space) (K : ℝ × ℝ → Space)
    (A : Set (ℝ × ℝ)) (N : ℝ × ℝ → Space) (J : ℝ × ℝ → ℝ)
    (h T : ℝ) (b₀ M Q : ι → ℝ) (f : GasState U T b₀ M) where
  flow : ∀ i, ModalFlow B ψ (M i) (Q i)
  voltage : V
  gas : GasState U T b₀ M
  exactGas : ∀ i, gas.val i = (flow i).survivors voltage U h (f.val i)
  midpoint : voltage = center (totalMoment ψ U Q f.val) (totalMoment ψ U Q gas.val)
  wall : ∀ i, IntegrableOn ((flow i).wallThermal voltage K N J T (b₀ i) (f.val i))
    ((flow i).exitPiece voltage U K A h) phaseVolume
  balance : totalFree ψ U T b₀ M Q gas.val +
    (∑ i, (flow i).outgoing voltage U K A N J T (b₀ i) h (f.val i)) =
      totalFree ψ U T b₀ M Q f.val

namespace GasFlight

theorem exists_flight (a : w.Outward N J) (wall : GrazingWall U)
    (c : ContDiff ℝ 1 B) (bc : HasCompactSupport B)
    (s : ContDiff ℝ 2 ψ) (cp : HasCompactSupport ψ)
    (van : ∀ y ∈ frontier U, ψ y = 0)
    (ph : 0 ≤ h) (pt : 0 < T) (pm : ∀ i, 0 < M i) (Q : ι → ℝ)
    (f : GasState U T b₀ M) : Nonempty (GasFlight B ψ U K A N J h T b₀ M Q f) := by
  obtain ⟨_,bm⟩ := bc.exists_bound_of_continuous c.continuous
  obtain ⟨_,bd⟩ := cp.exists_bound_of_continuous s.continuous
  obtain ⟨_,em⟩ := (cp.fderiv ℝ).exists_bound_of_continuous (s.continuous_fderiv (by norm_num))
  obtain ⟨F,z,eq,data,iw,id⟩ := entropy_step a wall c s bm em van (fun x _ => bd x)
    ph pt pm Q f.property
  exact ⟨F,z,⟨_,data⟩,fun _ => rfl,eq,iw,id⟩

end GasFlight
end PlasmaLean.Circular.Construction.Flow.Persist.Bath
