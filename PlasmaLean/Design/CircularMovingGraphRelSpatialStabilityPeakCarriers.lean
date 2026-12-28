/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakNonnegative

/-! # Thinning depends only on angular diffusion of charged carriers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable {H : ℝ}

theorem thin_charged (v : Spatial.Profiles d par f M N D)
    (pa : 0 < a) (pr : 0 < R) (pα : ∀ i, i ≠ 5 → 0 < α i)
    (pM : 0 ≤ M) (la : Flux.area R * loss pa M D ≤ 1)
    (pb : 0 < b) (ph : 0 < h) (ht : T ∈ Icc (0:ℝ) 10)
    (tail : leakage b h * (ceiling M D * volume.real (closedBall (0:Space) (R+1))) ≤ 1)
    (ctrl : ∀ i, i ≠ 5 → Controlled R h (reading f pa pr D T b α g i))
    (broad : (∫ x in patch (R+1) z h, carriers (f T (x+g))) ≤ h * H) :
    (∫ x in patch R z b, carriers (f T (x+g))) ≤ b * thinCost R H := by
  simp_rw [stock_sum]
  rw [integral_finsetSum _ (fun i _ => stock_int v i T g R z b)]
  have k (i : Fin 6) : (∫ x in patch R z b, stock (f T (x+g)) i) ≤
      b + b * exp (1/4) * (8*sheetArea R*cost + |H| * cost + 4) := by
    by_cases e : i = 5
    · subst i
      simp only [stock,show carrierWeight 5 = 0 by norm_num [carrierWeight,charges],
        zero_mul,integral_zero]
      have := sheetArea_nonneg R
      have := cost_nonneg
      positivity
    exact stock_thin v pa pr (pα i e) pM la pb ph ht tail (ctrl i e) broad
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => k i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold thinCost
  exact le_of_eq (by ring)

theorem narrow_charged (pr : 0 < R) (pα : ∀ i, i ≠ 5 → 0 < α i)
    (pM : 0 ≤ M) (pN : 0 ≤ N) (D J : ℝ) :
    ∃ h > (0:ℝ), ∃ u > (0:ℝ),
      ∀ {d : Calibrated} {par : Parameters} {f : ℝ → Space → Cell}
        {G : Fin 6 → Average.Spacetime → Space → ℝ} {Z : Total}
        {U : MaxwellGroup.State} {H : Space → Space} {Y : ℝ → MaxwellGroup.State}
        {P ε L : ℝ},
      let σ := fun j s => α j / s^3
      WholePulse d par masses (charges ε) σ 10 L P M G Z U H Y →
      Every.Traces d par masses (charges ε) σ 10 L P M G Z U H Y f →
      Spatial.Profiles d par f M N D →
      Measurable H → IntegrableOn H (ball 0 (P+1)) →
      (∀ j, Measurable (σ j)) → Singular L σ →
      (∀ i, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10), Acceleration ε i (fields U H Y s) J) →
      (∀ i, ∃ ρ : Space → ℝ, Integrable ρ ∧ (∀ p, 0 ≤ ρ p) ∧
        (∫ p, ρ p ∂PhaseMoment.cap D) ≤ 4 ∧
        (∀ᵐ x, ∀ᵐ p, ‖f 0 x (i,p)‖ ≤ ρ p)) →
      ∀ {T z K : ℝ} {g : Space}, T ∈ Icc (0:ℝ) 10 →
      (∫ x in patch (R+1) z h, carriers (f T (x+g))) ≤ h * K →
      ∀ b ∈ Ioc (0:ℝ) u,
        (∫ x in patch R z b, carriers (f T (x+g))) ≤ b * thinCost R K := by
  obtain ⟨a,pa,la⟩ := choose_gate M D R
  let : Nonempty {i : Fin 6 // i ≠ 5} := ⟨⟨0,by decide⟩⟩
  choose m pm c using fun i : {i : Fin 6 // i ≠ 5} => control pa pr (pα i i.2) pM pN D J
  obtain ⟨l,_,k⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  obtain ⟨u,pu,y⟩ := choose_width (pm l)
    (mul_nonneg (ceiling_nonneg pM D)
      (measureReal_nonneg (μ:=volume) (s:=closedBall (0:Space) (R+1))))
  refine ⟨m l,pm l,u,pu,?_⟩
  intro d par f G Z U H Y P ε L σ w e v mh ih mr sg acc start T z K g ht broad b hb
  refine thin_charged v pa pr pα pM la hb.1 (pm l) ht (y b hb) ?_ broad
  intro i hi
  obtain ⟨ρ,j,q,d₁,h⟩ := start i
  exact (c ⟨i,hi⟩ w e v mh ih mr sg (acc i) j q d₁ h hb.1 ht g).mono (k ⟨i,hi⟩ (Finset.mem_univ _))


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
