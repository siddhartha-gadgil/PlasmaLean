/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatAverage

/-! # A common aperture and width for all species -/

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

theorem Controlled.mono {F : ℝ → ℝ} (u : Controlled R h F) (l : r ≤ h) :
    Controlled R r F := by
  intro z
  exact (u z).imp_right fun k w hw => k w (hw.trans l)

theorem stock_thin (v : Spatial.Profiles d par f M N D)
    (pa : 0 < a) (pr : 0 < R) (pα : 0 < α i)
    (pM : 0 ≤ M) (la : Flux.area R * loss pa M D ≤ 1)
    (pb : 0 < b) (ph : 0 < h) (ht : T ∈ Icc (0:ℝ) 10)
    (tail : leakage b h * (ceiling M D * volume.real (closedBall (0:Space) (R+1))) ≤ 1)
    (ctrl : Controlled R h (reading f pa pr D T b α g i))
    (broad : (∫ x in patch (R+1) z h, carriers (f T (x+g))) ≤ h * H) :
    (∫ x in patch R z b, stock (f T (x+g)) i) ≤
      b + b * exp (1/4) * (8*sheetArea R*cost + |H| * cost + 4) := by
  rw [reading_eq v pa pr pb pα ht] at ctrl
  have j := mask_int v pa pr i T g
  apply le_trans (stock_sample v pa pr pb pM la i T z g)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sample_upper j (fun x => (mask_bounds v pa pr i T g x).1)
    (fun _ => mask_off v pa pr i T g) pb ph ctrl ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (mask_total v pa pr i T g)
      (leakage_nonneg pb h)).trans tail
  exact (integral_mono j.restrict (carriers_int v T g (R+1) z h)
    (fun x => (mask_bounds v pa pr i T g x).2.trans (stock_carriers v i T (x+g)))).trans broad

theorem thin (v : Spatial.Profiles d par f M N D)
    (pa : 0 < a) (pr : 0 < R) (pα : ∀ i, 0 < α i)
    (pM : 0 ≤ M) (la : Flux.area R * loss pa M D ≤ 1)
    (pb : 0 < b) (ph : 0 < h) (ht : T ∈ Icc (0:ℝ) 10)
    (tail : leakage b h * (ceiling M D * volume.real (closedBall (0:Space) (R+1))) ≤ 1)
    (ctrl : ∀ i, Controlled R h (reading f pa pr D T b α g i))
    (broad : (∫ x in patch (R+1) z h, carriers (f T (x+g))) ≤ h * H) :
    (∫ x in patch R z b, carriers (f T (x+g))) ≤ b * thinCost R H := by
  simp_rw [stock_sum]
  rw [integral_finsetSum _ (fun i _ => stock_int v i T g R z b)]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    stock_thin v pa pr (pα i) pM la pb ph ht tail (ctrl i) broad))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  unfold thinCost
  exact le_of_eq (by ring)


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
