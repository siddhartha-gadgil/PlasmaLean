/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupRaySubtract

/-! # Exact interior electric field formula for signed deviations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T}
    {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T}


/-- Subtracting a homogeneous radial comparator leaves the driven electric field
unchanged inside a tube with one doubled-regularizer margin. -/
theorem Window.driven (v : Window b J Y χ) (rad : Pulse.Exterior.Radial Y)
    (r : Mild.Pulse a h m pm k p D δ R x₀ u₀ u f)
    (z : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → MaxwellGroup.divergence u₀ φ ψ = 0)
    {ε : ℝ} (j : k.UnitAt ε) (ht : t ∈ Icc 0 T)
    {x : Space} (hx : x ∈ ball b (J-2*ε-t)) (e : Space) :
    let Y := u ⟨t,ht⟩ - MaxwellGroup.free t u₀
    let K := Retarded.doubled k x
    ⟪readE (k.observe Y x),e⟫ =
      1/(4*Real.pi) * (∫ s in (0:ℝ)..t, ∫ θ : Ray,
        Pulse.moment (Retarded.light K t θ (Retarded.charge m q e) (Retarded.electric m q e))
          s (f s-v.test.density s) ∂sphereLaw) := by
  intro Y K
  refine (r.driven_moments z ⟨t,ht⟩ x e).1.trans ?_
  obtain ⟨c,d,_⟩ := Retarded.doubled_ok k j x
  have i := inside_doubled j hx
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  apply integral_congr_ae
  filter_upwards with w
  exact (v.subtract rad r (electric_smooth pm q e) (charge_cont pm q e)
    (charge_odd m q e) i c d ht.2 hs w).symm

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
