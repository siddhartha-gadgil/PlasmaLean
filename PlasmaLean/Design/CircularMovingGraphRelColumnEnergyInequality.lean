/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyAbsorb

/-! # Weighted dissipation inequality at every time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Energy

open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {h R A K B a b α : ℝ} {χ : Y → ℝ} {u : ℝ → ℝ}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

variable {N : ℝ}

theorem spatial_cost (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (q : ∀ i z p, ‖Q i z p‖ ≤ N) (i : Fin 6) (c : Budget h R A K B χ u)
    (w : velocityLimit e M P D T par i ≤ A) (p : 0 < α)
    (pa : 0 < a) (pb : 0 < b) (m : 2*b ≤ h) {t : ℝ} (v : t ∈ Icc 0 T) :
    let W := Change.Harmonic.weight χ u
    (∫ x, squareTerms r Q i α a b W t x) ≤
      bulkCost r i N R α * K + (∫ x in tsupport χ, errorTerm r i B R α a b t x) -
        rateIntegral r i α a b W t / 2 := by
  intro W
  have o : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
  have pn : 0 ≤ N := (norm_nonneg _).trans (q i 0 0)
  have sm : ContDiff ℝ 1 W :=
    (Change.Harmonic.weight_smooth c.band c.profile.smooth).of_le (by simp)
  have j := (space_square r src i α pa pb sm (weight_compact c.band _) c.radial v).2.1
  have e := (error_confined r i B R α pa pb).restricted c.band.compact.isCompact v
  have d₀ := (dissipation_int r c i α pa pb m).2 t v
  obtain ⟨g,l⟩ := actual_drift r i c w p pa pb v
  have u₀ : ∀ x, ‖averaged r i a b t x‖ ≤ r.C := Translate.phase_bound r i pa pb t
  have f := cost_integral (N:=fun x => softRate α b x.2)
    (E:=driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t))
    (C:=spinError (speciesPhase r i t) (rectangle a b) (softRate α b))
    p c.band.bound c.bound (Change.Harmonic.weight_pos c.band c.profile) c.sup
    u₀ (Translate.source_bound q i pa pb t) (c.rate α pb m)
    c.band.compact.isCompact c.costs.1 j d₀ g e
  have b₀ : 2*r.C*N*(∫ x, W x) ≤ 2*r.C*N*K :=
    mul_le_mul_of_nonneg_left c.costs.2.1 (by positivity)
  change (∫ x, squareTerms r Q i α a b W t x) + rateIntegral r i α a b W t ≤
    (∫ x, fderiv ℝ W x (speciesFlow r i t x)*(averaged r i a b t x)^2) +
    2*r.C*N*(∫ x, W x) + ∫ x in tsupport χ, errorTerm r i B R α a b t x at f
  unfold bulkCost
  linarith only [f,b₀,l]

theorem cost_bound (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (q : ∀ i z p, ‖Q i z p‖ ≤ N) (i : Fin 6) (c : Budget h R A K B χ u)
    (w : velocityLimit e M P D T par i ≤ A) (p : 0 < α)
    (pa : 0 < a) (pb : 0 < b) (m : 2*b ≤ h) {t : ℝ} (v : t ∈ Icc 0 T)
    {ψ : ℝ → ℝ} (j : ψ t ∈ Icc (0:ℝ) 1 ∧ deriv ψ t ≤ 0) :
    let W := Change.Harmonic.weight χ u
    squareCost r Q i α a b ψ W t ≤
      bulkCost r i N R α * K + (∫ x in tsupport χ, errorTerm r i B R α a b t x) -
        ψ t * rateIntegral r i α a b W t / 2 := by
  intro W
  have pn : 0 ≤ N := (norm_nonneg _).trans (q i 0 0)
  have o : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
  have ww : ∀ x, 0 ≤ W x := Change.Harmonic.weight_pos c.band c.profile
  have k₀ : 0 ≤ K := (integral_nonneg ww).trans c.costs.2.1
  have cm := mul_nonneg (bulk_pos r i pn p c.band.bound) k₀
  have ne : 0 ≤ (∫ x in tsupport χ, errorTerm r i B R α a b t x) :=
    integral_nonneg (fun x => penalty_nonneg o c.bound c.band.bound p x)
  have z : 0 ≤ (∫ x, W x*(averaged r i a b t x)^2) :=
    integral_nonneg fun x => mul_nonneg (ww x) (sq_nonneg _)
  rw [squareCost]
  apply (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg j.2 z)).trans
  apply (mul_le_mul_of_nonneg_left (spatial_cost r src q i c w p pa pb m v) j.1.1).trans
  rw [mul_sub,← mul_div_assoc]
  exact sub_le_sub (mul_le_of_le_one_left (add_nonneg cm ne) j.1.2) le_rfl

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
