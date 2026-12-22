/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallRestart
public import PlasmaLean.Design.CircularWallRestartError
public import PlasmaLean.Design.CircularWallRebase

/-! # Stability of the translation vector under changes of launch and frequency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

theorem WallTrial.shift_data {P : Angles → Angles} {Z X : ℂ → Angles} {v u : Angles}
    {ω t r E M ε B J R : ℝ}
    (h : WallTrial (addReturn P v) Z X u ω t r E)
    (data : CanonicalData P X ω t M ε B J R) (rv : RealPair v) :
    CanonicalData (addReturn P v) X ω t M ε (E+‖u‖) J R := by
  apply data.add_translation rv
  intro z hz
  have id : residual (addReturn P v) X ω z =
      residual (fun x => addReturn P v x+u) X ω z-u := by simp only [residual]; abel
  change ‖residual (addReturn P v) X ω z‖ ≤ _
  rw [id]
  exact (norm_sub_le _ _).trans (add_le_add (h.small z hz) le_rfl)

theorem wall_compare {M γ ε s : ℝ} (hm : 2 ≤ M) (pg : 0 < γ)
    (pe' : 0 ≤ ε) (sm : ε ≤ 1/4) (ps : 0 < s) (us : s ≤ 1)
    (small : M*pinCost ε γ s ≤ 1/4) :
    ∃ K L : ℝ, 1 ≤ K ∧ 1 ≤ L ∧ ∀ {P : Angles → Angles} {Z X Y : ℂ → Angles}
      {v w u : Angles} {Ω ω b d a J R σ : ℝ},
      (∀ k : ℤ, k ≠ 0 → γ ≤ |(k:ℝ)|^6 * ‖divisor ω k‖) → Irrational (ω/(2*π)) →
      WallTrial P Z X v Ω (b+6*σ+6*σ) d 0 →
      WallTrial P (fun t => Z t+w) Y u ω (b+6*σ+6*σ) d 0 →
      (∃ B, CanonicalData P X Ω (b+6*σ+6*σ) M ε B J R) →
      (∀ A q t E, b+6*σ ≤ t → t ≤ b+6*σ+6*σ →
        WallTrial P (fun t => Z t+w) A q ω t (2*d) E →
        ∃ B, CanonicalData P A ω t M ε B J R) →
      RealPair w → ‖w‖ ≤ R → s < b → 0 < σ → σ ≤ 1 → 0 < a → a ≤ d → 3*d ≤ R →
      wallMove M L*J*(3*d) ≤ σ^42/2^44 →
      let e := (M+J*R+1)*‖w‖+M*|ω-Ω|
      wallError M K J*e ≤ σ^42/2^44 → wallMove M K*e ≤ a*σ^22/2 →
      ‖u-v‖ ≤ a ∧ ∀ z : ℂ, |z.im| < b → ‖Y z-(X z+w)‖ ≤ a := by
  obtain ⟨K,hk,solve⟩ := wall_solve hm pg pe' sm ps us small
  obtain ⟨L,hl,unique⟩ := wall_unique hm pg pe' sm ps us small
  refine ⟨K,L,hk,hl,?_⟩
  intro P Z X Y v w u Ω ω b d a J R σ lb irr x y data uniform rw' hw ls p unit pa ad fit tiny e err mv
  obtain ⟨B,h⟩ := data
  have pj := h.pj
  have pr := h.pr
  have pm : 0 < M := by linarith
  have pe : 0 ≤ e := by unfold e; positivity
  have start := x.restart rw' (h.restart_error (fun _ hz => x.exact_return hz) hw ω)
  have start' := start.weaken (D := a-a) (by linarith)
  obtain ⟨A,q,sol⟩ := solve (J := J) lb start' (fun C r t E low high tr => by
    obtain ⟨_,dt⟩ := uniform C (v+r) t E low high ((x.combine tr high).weaken (by linarith))
    exact ⟨_,tr.shift_data dt x.vr⟩) (by linarith) pe p unit pa (by linarith : a ≤ R) err mv
  have le : b+6*σ ≤ b+6*σ+6*σ := by linarith
  have comb := x.combine sol le
  have yy := y.restrict le
  obtain ⟨_,dy⟩ := uniform _ _ _ _ le_rfl le (yy.weaken (by linarith))
  obtain ⟨_,da⟩ := uniform _ _ _ _ le_rfl le (comb.weaken (by linarith))
  have near (z : ℂ) (hz : |z.im| < b+6*σ) : ‖A z-Y z‖ ≤ 3*d := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Z z+w) _).trans ?_
    rw [norm_sub_rev (Z z+w)]
    exact (add_le_add (comb.near z hz) (yy.near z hz)).trans (by linarith)
  obtain ⟨eq,same⟩ := unique lb irr dy ls p unit yy.vr (comb.pin.trans yy.pin.symm)
    comb.hol comb.periods da.real (fun _ hz => yy.exact_return hz)
    (fun _ hz => comb.exact_return hz) near fit (by linarith) tiny
  refine ⟨?_,fun z hz => ?_⟩
  · rw [← eq,add_sub_cancel_left]
    exact sol.size
  · rw [← same z hz]
    exact sol.near z (by linarith)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
