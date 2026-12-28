/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpAbsolute
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpInterface
public import PlasmaLean.Design.CircularMovingGraphRelSurveyMagnitude
public import PlasmaLean.Design.CircularMovingGraphRelSectionThreshold

/-! # Absolute delivered charge on every prescribed meridional half-plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Flights GraphMetric.Dilation

variable {κ : ℝ≥0} {ρ B γ : ℝ}

/-- Sufficient reference amplitude for an absolute charge budget in seconds
times the linked SI current. It contains no kinetic cap or cutoff. -/
def chargeThreshold (ρ ε γ B : ℝ) :=
  (B * SI.light * magneticUnit ε / γ) / (2*π*ρ*ρ / pulsePermeability)

theorem charge_bound (sh : Shape κ ρ w.v w.H) (p : 0 < ρ)
    (he : 0 < ε) (pl : 0 < Λ) (pg : 0 < γ)
    (a : chargeThreshold ρ ε γ B < w.l) :
    SI.light^2 * (B*Λ) < γ * |linkedSI w ε Λ| := by
  have pk : 0 < 2*π*ρ*ρ / pulsePermeability := by have := pulsePermeability_pos; positivity
  have pu := magnetic_positive he
  have pd := mul_pos light_pos pl
  unfold chargeThreshold at a
  have g := ((div_lt_iff₀ pk).mp a).trans_le
    ((mul_comm w.l _).le.trans (linked_amplitude w p sh))
  rw [linkedSI,abs_mul,abs_of_pos (div_pos pd pu)]
  have k := mul_lt_mul_of_pos_right ((div_lt_iff₀ pg).mp g) (div_pos pd pu)
  refine lt_of_eq_of_lt ?_ (k.trans_eq (by ring))
  field_simp

theorem TimeControl.absolute_budget (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (bound : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 1 →
      (2*u)⁻¹ * (∫ t in Ioc 0 10, ∫ x in {x : Space | |x 1-z| ≤ u},
        observation r t x) ≤ B*Λ)
    (m : z ∈ Ioo (-SI.light) SI.light) :
    amount (sectionCurrent r z) ≤ SI.light^2 * (B*Λ) := by
  have h : |z/SI.light| < 1 := by
    rw [abs_div,abs_of_pos light_pos,div_lt_iff₀ light_pos,one_mul]
    exact abs_lt.mpr m
  have l := q.sharp_absolute he pl h (right_mem_Ioc.mpr (by norm_num))
    (bound.mono fun _ hu => hu _ h.le)
  simpa only [amount,Real.norm_eq_abs,mul_div_cancel₀ _ light_pos.ne'] using l

theorem TimeControl.small_budget (q : TimeControl r M) (he : 0 < ε) (pl : 0 < Λ)
    (sh : Shape κ ρ w.v w.H) (p : 0 < ρ) (pg : 0 < γ)
    (a : chargeThreshold ρ ε γ B < w.l)
    (bound : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 1 →
      (2*u)⁻¹ * (∫ t in Ioc 0 10, ∫ x in {x : Space | |x 1-z| ≤ u},
        observation r t x) ≤ B*Λ)
    (m : z ∈ Ioo (-SI.light) SI.light) :
    Small (sectionCurrent r z) (γ * |linkedSI w ε Λ|) :=
  small ((q.law m).integrable.1)
    ((q.absolute_budget he pl bound m).trans_lt (charge_bound sh p he pl pg a))

end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
