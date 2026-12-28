/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupTangent

/-! # Uniform Lorentz work against a signed local error -/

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

open Rel.Kernel.Local.Reaction (allSlots)

variable {x : Total} {s S X : ℝ}


theorem work_bound (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (e : Smooth F) (cc : ∀ i, Continuous (c i)) (L S X : ℝ) :
    ∃ Y ≥ 0, ∀ {b : Space} {J t C s : ℝ} {κ : Space → ℝ} {x : Total},
      Probe b J t κ → s ∈ Icc 0 t → 0 ≤ C → LocalBound (ball b (J-s)) C x → Cutoff L x →
      |t-s| ≤ S → ∀ {T : ℝ} (k : MaxwellGroup.Kernel) (p : 0 ≤ T)
      (u : MaxwellGroup.History T) {H : ℝ} {D : Flight.Field},
      (∀ s x, ‖D.val s x‖ ≤ H) → Retarded.size k p u H s ≤ X → ∀ w : Ray,
      |Pulse.moment (Retarded.work m q (Species.E k p u) (Species.B k p D u)
        κ t w c (Retarded.multiplier m F w)) s x| ≤ Y*C := by
  obtain ⟨A,d,l⟩ := normal_bounds pm e cc L
  let U := A + A + |S| * (A * ‖q‖)
  have pu : 0 ≤ U := by unfold U; positivity
  refine ⟨Species.μ.real (allSlots L) * (U*|X|),by positivity,?_⟩
  intro b J t C s κ x a hs pc j off st T k p u H D h bx w
  let R := Retarded.size k p u H s
  have o : 1 ≤ R := size_one _ _ _ _ _
  apply a.phase hs pc j off w (mul_nonneg pu (abs_nonneg X))
  intro z hx
  obtain ⟨α,β,γ⟩ := l z.2.1 w _ hx
  have r := force_size k p u (q := q) pm h z.2.1 s (z.1,z.2.2)
  have y := ((fderiv ℝ (normal m F z.2.1 w) z.2.2).le_opNorm _).trans
    (mul_le_mul γ r (norm_nonneg _) d)
  rw [Real.norm_eq_abs] at y
  rw [eval,Retarded.work,Retarded.multiplier,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (bx.trans (le_abs_self X)) pu))
  rw [abs_mul]
  refine (add_le_add ((abs_add_le _ _).trans ((add_le_add α β).trans
    (le_mul_of_one_le_right (by positivity) o)))
    (mul_le_mul (st.trans (le_abs_self _)) y (abs_nonneg _) (abs_nonneg _))).trans ?_
  change (A+A)*R + |S| * (A * (‖q‖ * R)) ≤ U * R
  unfold U
  exact le_of_eq (by ring)

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
