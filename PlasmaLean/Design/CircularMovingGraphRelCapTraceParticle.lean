/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTrace

/-! # Blow-up at moving points of the corrected interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {L : ℕ → ℝ} {c d : ℕ → Space} {I O : Set Space}
    {α : Preparation} {κ : ℝ} {X : Zone α κ 1} {Y : Zone α κ 0.9}
    {e η M P R : ℝ} {f : ℕ → Total} {U : ℕ → MaxwellGroup.State}

open Classical in
def particles (X : Zone α κ 1) (Y : Zone α κ 0.9) (η : ℝ) (I O : Set Space)
    (z : Rel.Flight.Species.Phase) :=
  if z.1 ∈ I then distribution X η z.2 else
    if z.1 ∈ O then distribution Y (η*0.9) z.2 else 0

def shifted (y : Space) (z : Rel.Flight.Species.Phase) := (y+z.1,z.2)

theorem shift_mp (y : Space) : MeasurePreserving (shifted y) ν ν :=
  (measurePreserving_add_left volume y).prod (MeasurePreserving.id Rel.Flight.Species.μ)

theorem particle_eq (si : SideLimit L c d (core v.R v.z) I)
    (so : SideLimit L c d (core v.S v.w) O)
    (init : ∀ n, Initialized v H X Y e η M P R (L n) (f n) (U n)) :
    ∀ᵐ z ∂ν, ∀ᶠ n in atTop, f n (shifted (center L c d n) z) = particles X Y η I O z := by
  classical
  have h (n : ℕ) := (shift_mp (center L c d n)).quasiMeasurePreserving.ae (init n).2.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae si,
    Measure.quasiMeasurePreserving_fst.ae so,ae_all_iff.mpr h] with z i o g
  filter_upwards [i,o] with n a b
  obtain ⟨r,s,t⟩ := g n
  by_cases u : z.1 ∈ I
  · rw [particles,ite_eq_left u]
    exact r (a.mpr u)
  by_cases y : z.1 ∈ O
  · rw [particles,ite_eq_right u,ite_eq_left y]
    exact s ⟨b.mpr y,mt a.mp u⟩
  rw [particles,ite_eq_right u,ite_eq_right y]
  exact t (mt b.mp y)

theorem particle_limit (si : SideLimit L c d (core v.R v.z) I)
    (so : SideLimit L c d (core v.S v.w) O)
    (init : ∀ n, Initialized v H X Y e η M P R (L n) (f n) (U n)) (x : Space) (r : ℝ) :
    Tendsto (fun n => ∫ z in ball x r ×ˢ univ,
      ‖f n (shifted (center L c d n) z) - particles X Y η I O z‖^2 ∂ν) atTop (𝓝 0) := by
  let F := fun n z => f n (shifted (center L c d n) z)
  let G := particles X Y η I O
  have l : ∀ᵐ z ∂ν, ∀ᶠ n in atTop, F n z = G z := particle_eq si so init
  have m (n) : AEStronglyMeasurable (F n) ν :=
    (Lp.memLp (f n)).aestronglyMeasurable.comp_quasiMeasurePreserving
      (shift_mp _).quasiMeasurePreserving
  have j : AEStronglyMeasurable G ν := aestronglyMeasurable_of_tendsto_ae atTop m
    (l.mono fun _ h => tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  let S := closedBall x r ×ˢ CapLocal.slab P
  have cp : IsCompact S := (isCompact_closedBall ..).prod (CapLocal.slab_compact P)
  have i : Integrable (S.indicator (fun _ => (M+M)^2)) ν :=
    (integrable_indicator_iff cp.measurableSet).mpr (integrableOn_const cp.measure_lt_top.ne)
  have h (n) : ∀ᵐ z ∂ν, ‖F n z‖ ≤ M ∧ (z.2.2 ∉ closedBall 0 P → F n z = 0) := by
    have a := (shift_mp (center L c d n)).quasiMeasurePreserving
    filter_upwards [a.ae (init n).1.1.box,a.ae (init n).1.1.momentum] with z b g
    exact ⟨(Real.norm_of_nonneg b.1).le.trans b.2,g⟩
  have t := tendsto_integral_of_dominated_convergence (μ:=ν.restrict (ball x r ×ˢ univ))
    (F:=fun n z => ‖F n z - G z‖^2) (f:=fun _ => (0:ℝ)) _
    (fun n => ((m n).sub j).norm.pow 2 |>.restrict) i.restrict
  simp only [integral_zero] at t
  apply t
  · intro n
    filter_upwards [ae_restrict_of_ae l,ae_restrict_of_ae (ae_all_iff.mpr h),
      ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z g b d
    obtain ⟨k,e⟩ := g.exists
    rw [Real.norm_of_nonneg (sq_nonneg _),← e]
    by_cases o : z.2.2 ∈ closedBall 0 P
    · rw [indicator_of_mem (show z ∈ S from ⟨ball_subset_closedBall d.1,mem_univ _,o⟩)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (b n).1 (b k).1)) 2
    simp [(b n).2 o,(b k).2 o,S,CapLocal.slab,o]
  filter_upwards [ae_restrict_of_ae l] with z g
  exact tendsto_const_nhds.congr' (g.mono fun n e => by simp [e])

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
