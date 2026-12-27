/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorStep
public import PlasmaLean.Design.CircularSixRealLift
public import PlasmaLean.Design.CircularSweepTorus

/-! # From an exact interior trial to an embedded analytic field torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.InteriorSeed

open RotationSeries
variable {p : Poly} (s : InteriorSeed p)

/-- Distinct phases in a fundamental period give distinct physical points. -/
theorem launch_injective {H I : ℝ → ℝ} {η : ℝ} {Y : ℝ → Plane} {B : Space → Space}
    (curve : LiftCurve (s.lift B) H I s.d.Ω η Y)
    (ins : ∀ t, Y t ∈ band s.f s.r) (x y : ℝ)
    (eq : s.d.chart.C (Y x) = s.d.chart.C (Y y)) :
    ∃ n : ℤ, x = y + n • (2*π) := by
  obtain ⟨_,deg,low,_⟩ := curve
  have mono : StrictMono (fun t => (Y t).1) :=
    strictMono_of_deriv_pos fun t => lt_of_lt_of_le (by norm_num) (low t)
  obtain ⟨n,hn⟩ := chart_deck s.d (s.ins (ins x)) (s.ins (ins y)) eq
  have per : Function.Periodic (fun u => (Y u).1-u) (2*π) := by
    intro u
    simp [deg]
  have pn := per.zsmul n y
  refine ⟨n,mono.injective ?_⟩
  rw [hn]
  simp only [Prod.fst_add,Prod.smul_fst]
  linarith

/-- The zero-residual strip solution yields a real analytic degree-one launch,
an exact physical return law and a swept torus inside the protected collar. -/
theorem extract_trial {H I : ℝ → ℝ} {τ : ℝ}
    (ah : AnalyticOnNhd ℝ H univ) (dh : ∀ t, H (t+2*π) = H t + 2*π)
    (low : ∀ t, deriv H t ∈ Icc (1/2:ℝ) (3/2))
    (eq : ∀ t, I t = s.f (H t)) (pτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ τ ∧ ∀ {B P q X γ M b d}, s.Dynamics B →
      HolPatch (band s.f s.r) (s.lift B) (area s.d B) P q → 0 < b →
      Trial P X q H I s.d.Ω γ M b d 0 → CloseGraph X H I η →
      let Y := traceReal X
      let C := s.d.chart.C ∘ Y
      LiftCurve (s.lift B) H I s.d.Ω η Y ∧ (∀ t, Y t ∈ band s.f s.r) ∧
      Function.Periodic C (2*π) ∧ (∀ t, back B (2*π) (C t) = C (t+s.d.Ω)) ∧
      (∀ x y, C x = C y → ∃ n : ℤ, x = y + n • (2*π)) ∧
      SweptTorus s.region B C s.d.Ω s.d.k := by
  have ai : AnalyticOnNhd ℝ I univ := by
    rw [show I = s.f ∘ H from funext eq]
    exact fun t _ => (s.af _ trivial).comp (ah t trivial)
  have pi : Function.Periodic I (2*π) := fun t => by rw [eq,dh,s.pf,eq]
  obtain ⟨δ,pδ,stay⟩ := stay_real (H := H) (I := I) (band_open s.af.continuous s.r)
    (fun y => by simp [band,s.pf y.1]) (ah.continuous.prodMk ai.continuous)
    (fun t => by simp [dh,pi t]) (fun t => by simp [band,eq,s.rad])

  let η := min τ (min δ (1/8))
  refine ⟨η,by unfold η; positivity,min_le_left _ _,?_⟩
  intro B P q X γ M b d dyn h pb tr close Y C
  have inv (z : ℂ) (hz : |z.im| < b) : P (X z) = X (z+s.d.Ω) := by
    have u : ‖residual P X s.d.Ω z‖ ≤ 0 := by simpa using tr.small z hz
    exact sub_eq_zero.mp (norm_le_zero_iff.mp u)
  have slope (t) : deriv H t ∈ Icc (1/4:ℝ) 3 :=
    ⟨(by norm_num : (1/4:ℝ) ≤ 1/2).trans (low t).1,(low t).2.trans (by norm_num)⟩
  have curve := real_lift h.agree slope ai pi pb
    (show η ≤ 1/8 from min_le_of_right_le (min_le_right _ _)) tr close inv
  have ins (t) : Y t ∈ band s.f s.r :=
    stay t _ ((curve.2.2.2.2 t).1.trans (min_le_of_right_le (min_le_left _ _)))
  have tw := dyn.2.2.2.1
  refine ⟨curve,ins,?_,?_,s.launch_injective curve ins,
    sweep_torus s.d dyn.1 (band_open s.af.continuous _) tw curve ins s.d.irr⟩
  · intro t
    simp only [C,Y,Function.comp_apply,curve.2.1,(chart_periodic s.d _).1]
  · intro t
    unfold C Y
    rw [Function.comp_apply,Function.comp_apply,← curve.2.2.2.1]
    exact (tw _ (ins t)).2.2.1.2.1.symm

end Persist.InteriorSeed
end PlasmaLean.Circular.Construction.Flow
