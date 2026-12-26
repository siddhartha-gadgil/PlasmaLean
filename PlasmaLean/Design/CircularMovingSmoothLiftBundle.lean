/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSmoothLiftTranslation

/-! # Damped graph extensions with controlled angular translation energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton
open scoped ContDiff fwdDiff


open Frequency CurvedFace


/-- A single linear extension, supported in any prescribed thin collar, with
the endpoint estimate for every compatible family of angular translations. -/
theorem CurvedFace.damped_band_square (i : CurvedFace) {n m : ℕ} (pm : 1 ≤ m)
    (hs : m + 4 ≤ n+1) (pos : ∀ a b, 0 < i.R a b)
    {K : Set Space} (ck : IsClosed K) (off : Disjoint K (range i.toTestFace.map))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ (D : ScalarModes →ₗ[ℝ] (Space → Space)) (d : ℝ),
      0 < d ∧ d < ε ∧ Disjoint K (i.tube '' cellBand d) ∧
      ContDiff ℝ m (fun p : ScalarModes × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ range i.toTestFace.map → ContDiffAt ℝ ∞ (D x) y) ∧
      (∀ x y, y ∉ i.tube '' cellBand (d/2) → D x y = 0) ∧
      (∀ x q, D x (i.toTestFace.map q) = synthesis (n+1) x q • i.meridional q) ∧
      ∀ (e : Plane), (∀ k, |angularRate k e| ≤ R k 0) →
      ∀ P : AmbientShift, (∀ t r, |r| ≤ d → ∀ q, P.move t (i.tube (r,q)) = i.tube (r,q+t • e)) →
      ∀ x, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
        motionEnergy (shiftedMotion P (D x) (n+1) j)) := by
  obtain ⟨δ,pδ,bd⟩ := i.translated_motion
  obtain ⟨D,d,β,pd,hd,cb,kb,_,_,dis,cd,away,zero,trace,band⟩ :=
    i.damped_extension_band hs pos ck off (lt_min pe pδ)
  refine ⟨D,d,pd,(lt_min_iff.mp hd).1,dis,cd,away,zero,trace,?_⟩
  intro e he P sh x
  have cu : ContDiff ℝ 1 (D x) :=
    (cd.of_le (by exact_mod_cast pm : (1 : WithTop ℕ∞) ≤ m)).comp
      (contDiff_const.prodMk contDiff_id)
  exact bd d pd (lt_min_iff.mp hd).2 cb kb (by omega) x e he _
    (i.meridional_smooth pos) _ cu (zero x) (band x) P sh

end PlasmaLean.Circular.Construction.Flow.Persist
