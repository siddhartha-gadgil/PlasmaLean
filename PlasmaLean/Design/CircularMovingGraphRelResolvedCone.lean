/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDeparture
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorPulse

/-! # Local Maxwell cost with nonstationary launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {k : MaxwellGroup.Kernel} {h T ρ M N L ε R B : ℝ}
    {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {u : History T} {f : ℝ → Total} {F : ℝ → Total → Total}
    {V : ℝ → Cell} {ψ : ℝ × Space → ℝ} {H : Space → Space}

namespace Departure
variable {d : ℝ}

/-- In a thick layer, bound electric work by the phase error,
the regularization rim and the square of the initial curl. -/
theorem maxwell (v : Evolution m q pm k p D ρ M N F x₀ u₀ u f)
    (mag : ∀ᵐ x, u₀ x = magnetic (H x)) (c : Space)
    (station : Departure u₀ c (R+h) d) (unit : k.UnitAt h)
    (ph : 0 ≤ h) (l : h ≤ ε) (b : T+ε ≤ R)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (zero : ∀ t ∈ Icc 0 T, cellFlow m q (V t) = 0)
    (pn : ∀ x, 0 ≤ ψ x) (pu : ∀ t ∈ Icc 0 T, ∀ x, ψ (t,x) ≤ 1)
    (inr : ∀ t ∈ Icc 0 T, ∀ x ∈ ball c (R-ε-t), ψ (t,x) = 1)
    (ext : ∀ t ∈ Icc 0 T, ∀ x ∉ ball c (R-t), ψ (t,x) = 0)
    (cont : ContinuousOn (squareMass ψ f V) (Icc 0 T))
    (j : ∀ t ∈ Icc 0 T, Integrable (fun x => distSq (atPoint (f t) x) (V t) * ψ (t,x)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x, ‖(E k p u).val t x‖^2 * ψ (t,x)) ≤
      (∫ s in (0:ℝ)..t, squareMass ψ f V s * (2*flowCost q L) +
        (2*(rim R ε * (CapLocal.ceiling q B L)^2)+2*d)) * t := by
  let J := emission m q pm T v.equation.cont
  let G := MaxwellGroup.extend p (k.drive J)
  refine (electric_weight (U:=u (projIcc 0 T p t)) mag unit c (R-t)
    (fun x => ψ (t,x)) (fun x => pn _) (pu t ht) (ext t ht)).trans ?_
  rw [projIcc_of_mem p ht,v.field.equation,show R-t+h = R+h-t by ring]
  apply station.affine (X:=squareMass ψ f V) ht.1 ((extend_cont p (k.drive J)).intervalIntegrable _ _)
    (cont.mono (Icc_subset_Icc_right ht.2))
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  change ‖localization c (R+h-s) (G s)‖^2 ≤ _
  change ‖localization c (R+h-s) (-k.source (current m q pm (f (projIcc 0 T p s).val)))‖^2 ≤ _
  rw [projIcc_of_mem p hs',map_neg,norm_neg]
  exact (shell_cost pm ((v.box s hs').mono (budget s hs')) (mv s hs') (off s hs')
    (ov s hs') (zero s hs') c (R+h-s) (R-ε-s) unit (fun x => ψ (s,x)) (fun _ => pn _)
      (j s hs') (inr s hs')).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (rim_bound c ph l b hs') (sq_nonneg _)))

end Departure

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
