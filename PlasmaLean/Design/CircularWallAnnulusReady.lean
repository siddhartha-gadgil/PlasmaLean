/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnnulusCross

/-! # Compatible core and annulus motions on a pair of oriented faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData

def Ready (j i : CurvedFace) (L : ℝ) :=
  j.Outward (core j.R j.z) ∧ i.Outward (core i.R i.z) ∧
  circle 0 ∈ core j.R j.z ∧ closure (core j.R j.z) ⊆ core i.R i.z ∧
  j.Y = i.X ∧ 0 < L ∧ RegionField (core j.R j.z) (L • j.X) ∧
  RegionField (middleDomain j i) (L • i.X)

theorem Ready.motion {j i : CurvedFace} {L E : ℝ} (a : Ready j i L)
    {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ)
    (bound : normalizeCost L (magneticCost Φ (L • i.X) (middleDomain j i)) ≤ E) :
    AnnulusMotion j i Φ L E := by
  obtain ⟨oj,oi,axis,nest,e,pl,_,reg⟩ := a
  refine ⟨m,pl,by rwa [e],e,by rwa [e],?_⟩
  intro A test
  obtain ⟨cp,no,U,vac,sub⟩ := reg
  unfold CurvedFace.response CurvedFace.innerResponse
  rw [e]
  exact j.middle_flux i m oj oi axis nest cp vac sub no A test

theorem CurvedFace.cross_enlarge {j : CurvedFace} {Φ : ℝ → Space ≃ₜ Space}
    {C B E r a : ℝ} {b : ClockFace.Loss} (t : j.CrossTest Φ C E r a b)
    (pe : 0 ≤ E) (pr : 0 < r) (cb : C ≤ B) : j.CrossTest Φ B E r a b := by
  intro U du F af per
  exact (t U du F af per).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right cb (mul_nonneg pe (bulk_first_le af.contDiff pr.le).1)) _)

def InnerEstimate (j i : CurvedFace) (ε : ℝ) :=
  ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
    ∀ (Ψ Χ : ℝ → Space ≃ₜ Space) (L E : ℝ), Ready j i L → SmoothPath Ψ → SmoothPath Χ →
      j.normalSpeed Ψ = j.normalSpeed Χ →
      normalizeCost L (magneticCost Ψ (L • j.X) (core j.R j.z)) ≤ E →
      normalizeCost L (magneticCost Χ (L • i.X) (middleDomain j i)) ≤ E →
      massAt i Χ ≤ δ*E → OuterEstimate j Ψ E ε K

end Persist

end PlasmaLean.Circular.Construction.Flow
