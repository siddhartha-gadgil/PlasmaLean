/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorShift

/-! # Joint electromagnetic and kinetic control in stationary cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {Y : Pulse.Exterior.Profile} {t : ℝ}

variable {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u₀ : MaxwellGroup.State}
  {u : History T} {L K C α : ℝ} {ψ : ℝ × Space → ℝ}
variable {V : ℝ → Cell} {ε τ J B : ℝ} {F : Space → Space}


def phaseRhs (q : Fin 6 → ℝ) (A B C J K L ε z : ℝ) :=
  (z + C*A^3*(rim J ε * (CapLocal.ceiling q B L)^2)) *
        Real.exp ((1+K+C*A^2*flowCost q L)*A)

def stateRhs (q : Fin 6 → ℝ) (A B C J K L ε z : ℝ) :=
  A^2 * (phaseRhs q A B C J K L ε z * flowCost q L +
        rim J ε * (CapLocal.ceiling q B L)^2)

def ceilingRhs (q : Fin 6 → ℝ) (A B C J K L ε z : ℝ) :=
  max (phaseRhs q A B C J K L ε z) (stateRhs q A B C J K L ε z)

theorem ceilingRhs_limit (q : Fin 6 → ℝ) (A B C J K L : ℝ) {ε z : ℕ → ℝ}
    (e : Tendsto ε atTop (𝓝 0)) (h : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => ceilingRhs q A B C J K L (ε n) (z n)) atTop (𝓝 0) := by
  have c : Continuous (fun x : ℝ × ℝ => ceilingRhs q A B C J K L x.1 x.2) := by
    unfold ceilingRhs stateRhs phaseRhs rim
    fun_prop
  simpa [Function.comp_def,ceilingRhs,phaseRhs,stateRhs,rim] using
    (c.tendsto _).comp (e.prodMk_nhds h)

def Near (b c : Space) (d T : ℝ) (p : 0 ≤ T) (Y : Pulse.Exterior.Profile)
    (k : MaxwellGroup.Kernel) (u₀ : MaxwellGroup.State) (u : History T) (f : ℝ → Total)
    (Z : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    phaseDistance b c d (f t) Y t ≤ Z ∧
    stateDistance b c d k (u (projIcc 0 T p t)) u₀ ≤ Z ∧
    ‖localization c d (MaxwellGroup.Kernel.moved (-b) (u (projIcc 0 T p t)) -
      MaxwellGroup.Kernel.moved (-b) u₀)‖^2 ≤ Z

theorem near (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (pd : 0 < δ) (cy : ∀ i, ContDiff ℝ 1 (Y i)) (sy : ∀ i, HasCompactSupport (Y i))
    (rad : Radial Y) (cost : Cost G ρ q Y L K C) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (v : ∀ t ∈ Icc 0 T, ⇑(V t) =ᵐ[Species.μ] value Y t)
    (ode : ∀ t ∈ Ioo 0 T, ∀ᵐ y ∂Species.μ, dt Y t y = G t (V t) y - ρ * V t y)
    (off : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, L < ‖z.2.2‖ → f t z = 0)
    (mv : ∀ t ∈ Icc 0 T, MemLp (⇑(V t)) 2 Species.μ)
    (ov : ∀ t ∈ Icc 0 T, confined L (V t))
    (mag : ∀ᵐ x, u₀ x = magnetic (F x)) (b c : Space)
    (station : WaveZone.Stationary u₀ (b+c) (J+τ)) (unit : k.UnitAt τ)
    (ph : 0 ≤ τ) (le : τ ≤ ε) (pr : T+ε ≤ J)
    (budget : ∀ t ∈ Icc 0 T, M+t*N ≤ B)

    (ep : 0 < ε) {d : ℝ} (inner : d ≤ J-ε-T) :
    Near b c d T p Y k u₀ u f
      (ceilingRhs q T B C J K L ε (phaseDistance b c J (f 0) Y 0)) := by
  rw [phaseDistance_eq]
  intro t ht
  have l : d ≤ J-ε-t := by linarith [ht.2]
  have x := phase_cone r pd cy sy rad cost hk hc v ode off mv ov mag (b+c) station unit
    ph le pr budget ep t ht
  have m := field_cone r pd cy sy rad cost hk hc v ode off mv ov mag (b+c) station unit
    ph le pr budget ep t ht
  refine ⟨(phaseDistance_mono b c (Sample.initial_square (r.evolution.box t ht)) (mv t ht)
    (v t ht) l).trans (x.trans (le_max_left ..)),?_,?_⟩
  · rw [stateDistance_eq]
    exact (observed_local unit _ _ _).trans ((local_le _ _ (show d+τ ≤ J+τ-t by linarith)).trans
      (m.trans (le_max_right ..)))
  rw [moved_distance]
  exact (local_le _ _ (show d ≤ J+τ-t by linarith)).trans (m.trans (le_max_right ..))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
